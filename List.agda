-- Intro to computer-assisted proof

-- Lists 

{-# OPTIONS --allow-unsolved-metas #-}

module List where

open import PropositionalEquality
open import Bool
open import Nat


{- ∷ is entered as \:: -}

infixr 5 _∷_

{-
  List A is a datatype with two constructors [] and _∷_. 
  The constructor_∷_ needs an already constructed list to build a new list.
  Datatypes like this are called inductive.
-}

data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A      -- pronounced "cons"

-- 1 ∷ 3 ∷ (4 ∷ (17 ∷ []))


{- {_:_} is for implicit arguments -}

{- 
Implicit are arguments that can be left out in function definitions 
and function calls. 
They can also be explicitly given, but then in braces. 
-}

[_] : {A : Set} → A → List A
[ x ] = x ∷ []

{-
I can write the singleton list of just true as any of  

[ true ]
[_] true
[_] {Bool} true
-}

-- List append

infixr 5 _++_

{-
_++_ is a recursive function, 
the case for (x ∷ xs) uses a recursive call on xs. 
-}

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys) 


{-
++-assoc is a theorem proved by induction, 
the case for (x ∷ xs) involves an invocation of the induction hypothesis for xs.

Proof by induction is a function defined by recursion,
an invocation of the induction hypothesis is a recursive call.
-}

++-assoc : {A : Set} → (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs =  cong (_∷_ x) (++-assoc xs ys zs) 

++-identityʳ : {A : Set} → (xs : List A) → xs ≡ xs ++ []
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) = cong (_∷_ x) (++-identityʳ xs)


-- (Naive) list reverse

reverse : {A : Set} → List A → List A
reverse [] = []
reverse (x ∷ xs) = reverse xs ++ [ x ] 


reverse-++ : {A : Set} → (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
reverse-++ [] ys = --  ++-identityʳ (reverse ys)
 proof
  reverse ([] ++ ys)
 =⟨⟩
  reverse ys
 ≡⟨ ++-identityʳ (reverse ys) ⟩
  reverse ys ++ []
 =⟨⟩
  reverse ys ++ reverse []
 □

reverse-++ (x ∷ xs) ys = trans
                            (cong (_++ [ x ])  (reverse-++ xs ys))
                            (++-assoc (reverse ys) (reverse xs) [ x ]) 
{-
  reverse ((x ∷ xs) ++ ys) 
= reverse (x ∷ (xs ++ ys))
= reverse (xs ++ ys) ++ [ x ]
≡  ⟨ cong (_++ [ x ])  (reverse-++ xs ys) ⟩
  (reverse ys ++ reverse xs) ++ [ x ]
≡  ⟨ ++-assoc (reverse ys) (reverse xs) [ x ] ⟩
  reverse ys ++ (reverse xs ++ [ x ]) 
= reverse ys ++ reverse (x ∷ xs)
-}


{-  _++ is _++_ specialized to a fixed second argument      -}
{- I could also have written     λ zs → zs ++ [ x ]    using an "anonymous function" aka a "lambda")  -}


reverse-invol : {A : Set} → (xs : List A) → reverse (reverse xs) ≡ xs
reverse-invol [] = refl
reverse-invol (x ∷ xs) = trans (reverse-++ (reverse xs) [ x ]) (cong (_∷_ x) (reverse-invol xs))  


-- (Smart) list reverse 

reverseAcc :  {A : Set} → List A → List A → List A
reverseAcc acc [] = acc
reverseAcc acc (x ∷ xs) = reverseAcc (x ∷ acc) xs  

reverse-reverseAcc :  {A : Set} → (acc xs : List A) → reverse xs ++ acc ≡ reverseAcc acc xs
reverse-reverseAcc acc [] = refl
reverse-reverseAcc acc (x ∷ xs) = trans
                                    (++-assoc (reverse xs) [ x ] acc)
                                    (reverse-reverseAcc (x ∷ acc) xs) 
{-
  reverse (x ∷ xs) ++ acc 
= (reverse xs ++ [ x ]) ++ acc
≡  ⟨ ++-assoc (reverse xs) [ x ] acc ⟩
  reverse xs ++ ([ x ] ++ acc)
= reverse xs ++ x ∷ acc 
≡  ⟨ reverse-reverseAcc (x ∷ acc) xs ⟩
  reverseAcc (x ∷ acc) xs
= reverseAcc acc (x ∷ xs)
-}


reverse' : {A : Set} → List A → List A
reverse' xs = reverseAcc [] xs 

reverse-reverse' : {A : Set} → (xs : List A) → reverse xs ≡ reverse' xs
reverse-reverse' xs = trans
                        (++-identityʳ (reverse xs))
                        (reverse-reverseAcc [] xs) 
{-
  reverse xs
≡
  reverse xs ++ []
≡  
  reverseAcc [] xs
= reverse' xs
-}


dec-eq-list : {A : Set} → (A → A → Bool) → List A → List A → Bool
dec-eq-list _≟_ [] [] = true
dec-eq-list _≟_ [] (_ ∷ _) = false
dec-eq-list _≟_ (x ∷ xs) [] = false
dec-eq-list _≟_ (x ∷ xs) (y ∷ ys) = (x ≟ y) ∧ dec-eq-list _≟_ xs ys 



-- Map

map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) =  f x ∷ map f xs  


map-++ : {A B : Set} → (f : A → B) → (xs ys : List A) →
                                   map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f [] ys = refl
map-++ f (x ∷ xs) ys = cong (_∷_ _) (map-++ f xs ys) 



{- ∘ is entered as \circ -}

_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
                            -- function composition, ∘ is pronounced "after"
(g ∘ f) x = g (f x)

{-
I'd really prefer to write   x >> (f ; g) = (x >> f) >> g   , 
but the notation and argument order of function application and composition 
is quite fixed in the mathematics tradition.
-}

map-∘ : {A B C : Set} → (g : B → C) → (f : A → B) → (xs : List A) →
                                    map (g ∘ f) xs ≡ map g (map f xs)
map-∘ g f [] = refl
map-∘ g f (x ∷ xs) = cong (_∷_ (g (f x))) (map-∘ g f xs)


map-reverse : {A B : Set} → (f : A → B) → (xs : List A) →
                                    map f (reverse xs) ≡ reverse (map f xs)
map-reverse f [] = refl
map-reverse f (x ∷ xs) = trans
                            (map-++ f (reverse xs) [ x ])
                            (cong (_++ [ f x ]) (map-reverse f xs)) 


-- Filter

filter : {A : Set} → (p : A → Bool) → List A → List A
filter p [] = []
filter p (x ∷ xs) = if p x then x ∷ filter p xs else filter p xs
                  -- (if p x then [ x ] else []) ++ filter p xs 

filter-++ : {A : Set} → (p : A → Bool) → (xs ys : List A) →
                          filter p (xs ++ ys) ≡ filter p xs ++ filter p ys
filter-++ p [] ys = refl
filter-++ p (x ∷ xs) ys with p x
filter-++ p (x ∷ xs) ys | true = cong (_∷_ x) (filter-++ p xs ys)
filter-++ p (x ∷ xs) ys | false = filter-++ p xs ys 
 

filter-∘ : {A : Set} → (p q : A → Bool) → (xs : List A) →
                          filter (λ x → p x ∧ q x) xs ≡ filter q (filter p xs)
filter-∘ p q xs = {!!} 


filter-reverse : {A : Set} → (p : A → Bool) → (xs : List A) →
                          filter p (reverse xs) ≡ reverse (filter p xs)
filter-reverse p xs = {!!}



-- Length

length : {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)


map-length : {A B : Set} → (f : A → B) → (xs : List A) →
                          length (map f xs) ≡ length xs
map-length f [] = refl
map-length f (x ∷ xs) = cong suc (map-length f xs)  

snoc-length : {A : Set} → (x : A) → (xs : List A) →
                          length (xs ++ [ x ]) ≡ suc (length xs)
snoc-length _ [] = refl
snoc-length x (_ ∷ xs) = cong suc (snoc-length x xs) 

reverse-length : {A : Set} → (xs : List A) →
                          length (reverse xs) ≡ length xs
reverse-length [] = refl
reverse-length (x ∷ xs) = trans
                             (snoc-length x (reverse xs))
                             (cong suc (reverse-length xs)) 


++-length : {A : Set} → (xs ys : List A) →
                          length (xs ++ ys) ≡ length xs + length ys
++-length {A} [] ys = -- refl
 proof
  length ([] ++ ys)
 =⟨⟩
  length ys
 =⟨⟩ 
  length nil + length ys
 □
    where nil : List A
          nil = [] 
++-length (x ∷ xs) ys =
 proof
  length ((x ∷ xs) ++ ys)
 =⟨⟩ 
  suc (length (xs ++ ys))
 ≡⟨  cong suc (++-length xs ys) ⟩
  suc (length xs + length ys) 
 =⟨⟩
  length (x ∷ xs) + length ys
 □
 

