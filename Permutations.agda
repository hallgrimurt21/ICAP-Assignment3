-- Intro to computer-assisted proof

-- Permutations

{-# OPTIONS --allow-unsolved-metas #-}

module Permutations where

open import Bool
open import Nat
open import List
open import PropositionalEquality
open import Logic


-- Permutations as sequences of swaps

{- ≈ is entered as \approx -}

infix 3 _≈_

data _≈_ {A : Set} : List A → List A → Set where
   ≈[] : [] ≈ []
   cong∷ : {x : A} → {xs ys : List A} → xs ≈ ys → x ∷ xs ≈ x ∷ ys
   swap : {x y : A} → {xs : List A} → x ∷ y ∷ xs ≈ y ∷ x ∷ xs
   ≈-trans : {xs ys zs : List A} → xs ≈ ys → ys ≈ zs → xs ≈ zs

≈-refl : {A : Set} → {xs : List A} → xs ≈ xs
≈-refl {_} {[]} = ≈[]
≈-refl {_} {x ∷ xs} = cong∷ (≈-refl {_} {xs}) 

≈-sym : {A : Set} → {xs ys : List A} → xs ≈ ys → ys ≈ xs
≈-sym ≈[] = ≈[]
≈-sym (cong∷ p) = cong∷ (≈-sym p)
≈-sym swap = swap
≈-sym (≈-trans p q) = ≈-trans (≈-sym q) (≈-sym p)  


123≈321 : 1 ∷ 2 ∷ 3 ∷ [] ≈ 3 ∷ 2 ∷ 1 ∷ []
123≈321 = ≈-trans swap (≈-trans (cong∷ swap) swap ) 


-- Positions of elements in a list

{- ∈ is entered as \in -}

infix 3 _∈_

data _∈_ {A : Set} (x : A) : List A → Set where
  h : {ys : List A} → x ∈ x ∷ ys
  þ : {y : A} → {ys : List A} → x ∈ ys → x ∈ y ∷ ys


3∈1234 : 3 ∈ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []
3∈1234 = þ (þ h)

∈?f : (x : ℕ) → (ys : List ℕ) → Dec (x ∈ ys)
∈?f x [] = no  (λ ())
∈?f x (y ∷ ys) with x ≡? y
∈?f x (.x ∷ ys) | yes refl = yes h
∈?f x (y ∷ ys) | no p with ∈?f x ys
∈?f x (y ∷ ys) | no p | yes q = yes (þ q)
∈?f x (y ∷ ys) | no p | no q =  -- no (λ { h →  p refl ; (þ r) → q r } )
                                no f
                                  where
                                    f : x ∈ y ∷ ys →  ⊥
                                    f h = p refl
                                    f (þ r) = q r




-- Permutations as 1-1 correspondences of positions in a list

≈-fwd : {A : Set} → {xs ys : List A} → xs ≈ ys → {z : A} → z ∈ xs → z ∈ ys
-- ≈-fwd ≈[] ()                       -- this line is not strictly necessary, but you can have it 
≈-fwd (cong∷ p) h = h
≈-fwd (cong∷ p) (þ q) = þ (≈-fwd p q )
≈-fwd swap h = þ h
≈-fwd swap (þ h) = h
≈-fwd swap (þ (þ q)) = þ (þ q)
≈-fwd (≈-trans p q) r = ≈-fwd q (≈-fwd p r)  


≈-bwd : {A : Set} → {xs ys : List A} → xs ≈ ys → {z : A} → z ∈ ys → z ∈ xs
-- ≈-bwd ≈[] ()                       -- this line is not strictly necessary, but you can have it 
≈-bwd (cong∷ p) h = h
≈-bwd (cong∷ p) (þ q) = þ (≈-bwd p q )
≈-bwd swap h = þ h
≈-bwd swap (þ h) = h
≈-bwd swap (þ (þ q)) = þ (þ q)
≈-bwd (≈-trans p q) r = ≈-bwd p (≈-bwd q r)

bwd-≡s-fwd : {A : Set} → {xs ys : List A} → (p : xs ≈ ys) → {z : A} → (q : z ∈ ys) → ≈-bwd p q ≡ ≈-fwd (≈-sym p) q
bwd-≡s-fwd (cong∷ p) h = refl
bwd-≡s-fwd (cong∷ p) (þ q) = cong þ (bwd-≡s-fwd p q)
bwd-≡s-fwd swap h = refl
bwd-≡s-fwd swap (þ h) = refl
bwd-≡s-fwd swap (þ (þ q)) = refl
bwd-≡s-fwd (≈-trans p q) r = trans
                               (bwd-≡s-fwd p (≈-bwd q r))
                               (cong (≈-fwd (≈-sym p)) (bwd-≡s-fwd q r))  

≈-fwd-bwd : {A : Set} → {xs ys : List A} → (p : xs ≈ ys) → {z : A} → (q : z ∈ xs) → ≈-bwd p (≈-fwd p q) ≡ q
≈-fwd-bwd (cong∷ p) h = refl
≈-fwd-bwd (cong∷ p) (þ q) = cong þ (≈-fwd-bwd p q) 
≈-fwd-bwd swap h = refl
≈-fwd-bwd swap (þ h) = refl
≈-fwd-bwd swap (þ (þ q)) = refl
≈-fwd-bwd (≈-trans p q) r = trans (cong (≈-bwd p) (≈-fwd-bwd q (≈-fwd p r))) (≈-fwd-bwd p r) 

≈-bwd-fwd : {A : Set} → {xs ys : List A} → (p : xs ≈ ys) → {z : A} → (q : z ∈ ys) → ≈-fwd p (≈-bwd p q) ≡ q
≈-bwd-fwd (cong∷ p) h = refl
≈-bwd-fwd (cong∷ p) (þ q) = cong þ (≈-bwd-fwd p q) 
≈-bwd-fwd swap h = refl
≈-bwd-fwd swap (þ h) = refl
≈-bwd-fwd swap (þ (þ q)) = refl
≈-bwd-fwd (≈-trans p q) r = trans (cong (≈-fwd q) (≈-bwd-fwd p (≈-bwd q r))) (≈-bwd-fwd q r) 

