module LispParser where

import Data.Text as Txt
import Lisp (Pos (..))
import Lisp qualified as L
import Text.Megaparsec qualified as M
import Text.Megaparsec.Char qualified as MC
import Text.Megaparsec.Char.Lexer qualified as ML

data ParsedLispVal
    = PlNil !Pos
    | PlAtom !Pos Text
    | PlInt !Pos Int
    | PlString !Pos Text
    | PlBool !Pos Bool
    | PlList !Pos [ParsedLispVal]
    deriving (Show, Eq)

-- | Return a parsed lisp value with it's position zeroed out.
removePos :: ParsedLispVal -> ParsedLispVal
removePos (PlNil _) = PlNil L.noPos
removePos (PlAtom _ a) = PlAtom L.noPos a
removePos (PlInt _ i) = PlInt L.noPos i
removePos (PlString _ s) = PlString L.noPos s
removePos (PlBool _ b) = PlBool L.noPos b
removePos (PlList _ ls) = PlList L.noPos (removePos <$> ls)

-- | Return the position of a parsed value
getPos :: ParsedLispVal -> Pos
getPos (PlNil p) = p
getPos (PlAtom p _) = p
getPos (PlInt p _) = p
getPos (PlString p _) = p
getPos (PlBool p _) = p
getPos (PlList p _) = p

-- | return the name of a parsed lisp element
nameOf :: ParsedLispVal -> Text
nameOf (PlNil _) = "nil"
nameOf (PlAtom _ _) = "atom"
nameOf (PlInt _ _) = "int"
nameOf (PlString _ _) = "string"
nameOf (PlBool _ _) = "bool"
nameOf (PlList _ xs) = "list [" `append` Txt.unwords (nameOf <$> xs) `append` "]"

-- nameOf (PlList _ xs) = "list"

type LispParser = M.Parsec Void Text

parse' :: LispParser a -> Text -> Either Text a
parse' p t =
    case M.parse (scn *> p <* scn <* M.eof) "" t of
        Left bundle -> Left . Txt.pack $ M.errorBundlePretty bundle
        Right xs -> Right xs

-- >>> parse (+ 1 2)
parse :: Text -> Either Text ParsedLispVal
parse = parse' lispVal

parseMany :: Text -> Either Text [ParsedLispVal]
parseMany = parse' (M.many lispVal)

lispVal :: LispParser ParsedLispVal
lispVal =
    scn
        *> M.choice
            [ pNil
            , pBoolVal
            , M.try pSpecialIdentifier
            , M.try pNumber
            , pString
            , pAtom
            , pList
            ]
        <* scn

pNil :: LispParser ParsedLispVal
pNil = do
    p <- atPos
    _ <- symbol "nil"
    pure $ PlNil p

pBoolVal :: LispParser ParsedLispVal
pBoolVal = do
    p <- atPos
    M.choice
        [ symbol "#t" $> PlBool p True
        , symbol "#f" $> PlBool p False
        ]

pNumber :: LispParser ParsedLispVal
pNumber = do
    p <- atPos
    v <- negSigned ML.decimal
    pure $ PlInt p v

pString :: LispParser ParsedLispVal
pString = do
    p <- atPos
    v' <- stringLiteral
    pure $ PlString p v'

pAtom :: LispParser ParsedLispVal
pAtom = do
    p <- atPos
    v' <- identifier
    pure $ PlAtom p v'

pList :: LispParser ParsedLispVal
pList = do
    p <- atPos
    symbol "("
    xs <- M.many lispVal
    symbol ")"
    pure $ PlList p xs

pSpecialIdentifier :: LispParser ParsedLispVal
pSpecialIdentifier = do
    p <- atPos
    M.try $
        M.choice
            [ symbol "->" $> PlAtom p "->"
            , symbol "=>" $> PlAtom p "=>"
            ]

negSigned :: (Num a) => LispParser a -> LispParser a
negSigned p = do
    sign <- M.try . M.optional $ symbol "-"
    case sign of
        Just _ -> negate <$> p
        _ -> p

lineCmnt :: LispParser ()
lineCmnt = ML.skipLineComment ";"

blockCmnt :: LispParser ()
blockCmnt = ML.skipBlockComment "#|" "|#"

stringLiteral :: LispParser Text
stringLiteral = MC.char '"' >> Txt.pack <$> M.manyTill ML.charLiteral (MC.char '"')

scn :: LispParser ()
scn = ML.space MC.space1 lineCmnt blockCmnt

symbol :: Text -> LispParser ()
symbol = void . symbol'

symbol' :: Text -> LispParser Text
symbol' = ML.symbol pass

identifier :: LispParser Text
identifier = do
    c <- MC.letterChar <|> M.oneOf (":-+/*=|&><_∀λ" :: [Char])
    cs <- M.many (MC.alphaNumChar <|> M.oneOf (":!#$%&*+/<=>?@\\^|-~_" :: [Char]))
    pure . Txt.pack $ c : cs

atPos :: LispParser Pos
atPos = do
    p <- M.getSourcePos
    pure $ Pos (M.unPos $ M.sourceLine p) (M.unPos $ M.sourceColumn p)
