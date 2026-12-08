-- Intro to computer-assisted proof

-- Vectors (length-aware lists)

{-# OPTIONS --allow-unsolved-metas #-}

module Vec where

open import Bool
open import Nat
open import Fin
open import List renaming (_++_ to _++L_ ; ++-identityʳ to ++-identityʳL ; ++-assoc to ++-assocL ;
                           reverse to reverseL ;
                           reverseAcc to reverseLAcc ; reverse' to reverseL';
                           reverse-reverseAcc to reverse-reverseAccL ; reverse-reverse' to reverse-reverseL')
open import PropositionalEquality
open import Logic


infixr 5 _∷_

data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)

v1234 : Vec ℕ 4  
v1234 = 1 ∷ 2 ∷ 3 ∷ 4 ∷ []

head : {A : Set} → {n : ℕ} → Vec A (suc n) → A
head (x ∷ _) = x

tail : {A : Set} → {n : ℕ} → Vec A (suc n) → Vec A n
tail (_ ∷ xs) = xs

infixr 5 _++_

_++_ : {A : Set} → {m n : ℕ} → Vec A m → Vec A n → Vec A (m +  n)
[] ++ ys = ys
-- relies on zero + n = n
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
-- relies on suc m + n = suc (m + n) 

infixr 5 _++'_

-- This is not real concatenation.
-- It happens to be contatenation of the reverse of xs with ys.
_++'_ : {A : Set} → {m n : ℕ} → Vec A m → Vec A n → Vec A (m +' n)
[] ++' ys = ys
(x ∷ xs) ++' ys = xs ++' x ∷ ys    -- We cannot put  x ∷ (xs ++ ys)  here
-- relies on suc m +' n = m +' suc n

concat : {A : Set} → {m n : ℕ} → Vec (Vec A n) m → Vec A (m * n)
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

cast : {A : Set} → {m n : ℕ} → m ≡ n → Vec A m → Vec A n
cast refl xs = xs 


reverse : {A : Set} → {n : ℕ} → Vec A n → Vec A n
reverse [] = []
reverse {_} {suc n} (x ∷ xs) = cast (+-comm n 1)  (reverse xs ++ (x ∷ [])) 





lookup : {A : Set} → {n : ℕ} → Vec A n → Fin n → A
lookup (x ∷ xs) zero = x
lookup (x ∷ xs) (suc i) = lookup xs i


removeAt : {A : Set} → {n : ℕ} → Vec A (suc n) → Fin (suc n) → Vec A n 
removeAt (x ∷ xs) zero = xs
removeAt (x ∷ xs@(_ ∷ _)) (suc i) = x ∷ removeAt xs i


pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

removeAt' : {A : Set} → {n : ℕ} → Vec A n → Fin n → Vec A (pred n)
removeAt' [] () 
removeAt' (x ∷ xs) zero = xs
removeAt' (x ∷ xs@(_ ∷ _)) (suc i) = x ∷ removeAt' xs i


insertAt :  {A : Set} → {n : ℕ} → Vec A n → Fin (suc n) → A →  Vec A (suc n)
insertAt xs zero y =  y ∷ xs
insertAt (x ∷ xs) (suc i) y =  x ∷ insertAt xs i y 

insert-removeAt : {A : Set} → {n : ℕ} → (xs : Vec A (suc n)) → (i : Fin (suc n)) →
                  insertAt (removeAt xs i) i (lookup xs i) ≡ xs
insert-removeAt (x ∷ xs) zero = refl
insert-removeAt (x ∷ xs@(_ ∷ _)) (suc i) = cong (_∷_ x) (insert-removeAt xs i)  



∷-cast : {A : Set} → {m n : ℕ} → (p : m ≡ n) → (x : A) → (xs : Vec A m) →
                                        cast (cong suc p) (x ∷ xs) ≡ x ∷ cast p xs 
∷-cast refl x xs = refl 

++-identityʳ : {A : Set} → {m : ℕ} → (xs : Vec A m) → 
               cast (+-identityʳ m) xs ≡ xs ++ []
++-identityʳ [] = refl
++-identityʳ {_} {suc m} (x ∷ xs) = trans
                            (∷-cast (+-identityʳ m) x xs)
                            (cong (_∷_ x) (++-identityʳ xs))

++-assoc : {A : Set} → {m n p : ℕ} → (xs : Vec A m) → (ys : Vec A n) → (zs : Vec A p) →
               cast (+-assoc m n p) ((xs ++ ys) ++ zs) ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc {_} {suc m} {n} {p} (x ∷ xs) ys zs = trans
                            (∷-cast (+-assoc m n p) x ((xs ++ ys) ++ zs))
                            (cong (_∷_ x) (++-assoc xs ys zs))

reverseAcc :  {A : Set} → {m n : ℕ} → Vec A m → Vec A n → Vec A (n + m)
reverseAcc acc [] = acc
reverseAcc {_} {m} {suc n} acc (x ∷ xs) = cast (sym (suc-lemma n m)) (reverseAcc (x ∷ acc) xs)

reverse' : {A : Set} → {n : ℕ} → Vec A n → Vec A n
reverse' {_} {n} xs = cast (sym (+-identityʳ n)) (reverseAcc [] xs)

reverse-reverseAcc :  {A : Set} → {m n : ℕ} → (acc : Vec A m) → (xs : Vec A n) →
                               reverse xs ++ acc ≡ reverseAcc acc xs
reverse-reverseAcc acc xs = {!!}

reverse-reverse' : {A : Set} → {n : ℕ} → (xs : Vec A n) →
                               reverse xs ≡ reverse' xs
reverse-reverse' xs = {!!} 



toℕ : {n : ℕ} → Fin n → ℕ
toℕ zero = zero
toℕ (suc i) = suc (toℕ i) 


{-
infixl 6 _∸_

_∸_ : ℕ → ℕ → ℕ      

m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n =  m ∸ n 
-}

infixl 6 _-_

_-_ : (n : ℕ) → Fin (suc n) → ℕ
n - zero = n
zero - suc ()
suc n - suc i = n - i 


take : {A : Set} → {n : ℕ} → (i : Fin (suc n)) → Vec A n → Vec A (toℕ i)
take zero xs = []
-- take (suc ()) [] 
take (suc i) (x ∷ xs) = x ∷ take i xs 

drop : {A : Set} → {n : ℕ} → (i : Fin (suc n)) → Vec A n → Vec A (n - i)
drop zero xs = xs
-- drop (suc ()) [] 
drop (suc i) (x ∷ xs) = drop i xs


+-- : (n : ℕ) → (i : Fin (suc n)) → toℕ i + (n - i) ≡ n 
+-- n zero = refl
-- +-- zero (suc ())
+-- (suc n) (suc i) = cong suc (+-- n i)  

++-take-drop : {A : Set} → {n : ℕ} → (i : Fin (suc n)) → (xs : Vec A n) →
   cast (+-- n i) (take i xs ++ drop i xs) ≡ xs
++-take-drop {_} {n} zero xs = refl
-- ++-take-drop {_} {zero} (suc ()) [] 
++-take-drop {_} {suc n} (suc i) (x ∷ xs) = trans
                                              (∷-cast (+-- n i) x (take i xs ++ drop i xs))
                                              (cong (_∷_ x) (++-take-drop i xs))   
