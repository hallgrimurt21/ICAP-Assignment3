-- Intro to computer-assisted proof

-- Sorting

{-# OPTIONS --allow-unsolved-metas #-}

module Sorting where

open import Bool
open import Nat
open import List
open import PropositionalEquality
open import Logic
open import Permutations


insert : ℕ → List ℕ → List ℕ
insert x [] =  [ x ]
insert x (y ∷ ys) with x ≤? y
... | yes _ =  x ∷ y ∷ ys
... | no _ =  y ∷ insert x ys


insertion-sort : List ℕ → List ℕ
insertion-sort [] = []
insertion-sort (x ∷ xs) =   insert x (insertion-sort xs)


-- Insertion sort preserves length

insert-inc-length : (x : ℕ) → (ys : List ℕ) →
                               suc (length ys) ≡ length (insert x ys)
insert-inc-length x [] = refl
insert-inc-length x (y ∷ ys) with x ≤? y
... | yes _ = refl
... | no _ = cong suc (insert-inc-length x ys)  

insertion-sort-pres-length : (xs : List ℕ) →
                               length xs ≡ length (insertion-sort xs)
insertion-sort-pres-length [] = refl 
insertion-sort-pres-length (x ∷ xs) =
          trans
            (cong suc (insertion-sort-pres-length xs))
            (insert-inc-length x (insertion-sort xs)) 


-- Insertion sort sorts

infix 4 _≤all_

data _≤all_ (x : ℕ) : List ℕ → Set where
  [] : x ≤all []
  _∷_ : {y : ℕ} → {ys : List ℕ} → x ≤ y → x ≤all ys → x ≤all y ∷ ys


1≤all23 : 1 ≤all 2 ∷ 3 ∷ []
1≤all23 = s≤s (z≤n {1}) ∷ s≤s (z≤n {2}) ∷ []

≤all-trans : {x y : ℕ} → {ys : List ℕ} →
                               x ≤ y → y ≤all ys → x ≤all ys
≤all-trans p [] = []
≤all-trans p (q ∷ qs) = ≤-trans p q  ∷ ≤all-trans p qs  

data Sorted : List ℕ → Set where
  [] : Sorted []
  _∷_ : {x : ℕ} → {xs : List ℕ} → x ≤all xs → Sorted xs → Sorted (x ∷ xs)

≤all-insert : {x y : ℕ} → {zs : List ℕ} →
                               x ≤ y → x ≤all zs → x ≤all insert y zs
≤all-insert p [] =  p ∷ []
≤all-insert {_} {y} {z ∷ zs} p (q ∷ qs) with y ≤? z
... | yes r = p ∷ q ∷ qs
... | no r = q ∷ ≤all-insert p qs  

insert-pres-sorted : (x : ℕ) → (ys : List ℕ) →
                               Sorted ys → Sorted (insert x ys)
insert-pres-sorted x .[] [] = [] ∷ []
insert-pres-sorted x (y ∷ ys) (p ∷ ps) with x ≤? y
... | yes q =  ((q ∷ ≤all-trans q p )) ∷ p ∷ ps
... | no q =  ≤all-insert (≤-total q) p  ∷ insert-pres-sorted x ys ps  

insertion-sort-sorts : (xs : List ℕ) → Sorted (insertion-sort xs)
insertion-sort-sorts [] = []
insertion-sort-sorts (x ∷ xs) =
  insert-pres-sorted x (insertion-sort xs) (insertion-sort-sorts xs) 


-- Insertion sort permutes

insert-permutes : (x : ℕ) → (ys : List ℕ) → x ∷ ys ≈ insert x ys
insert-permutes x [] = ≈-refl
insert-permutes x (y ∷ ys) with x ≤? y
insert-permutes x (y ∷ ys) | yes _ = ≈-refl
insert-permutes x (y ∷ ys) | no _  = ≈-trans swap (cong∷ {_} {y} (insert-permutes x ys))

insertion-sort-permutes : (xs : List ℕ) → xs ≈ insertion-sort xs
insertion-sort-permutes [] = ≈[]
insertion-sort-permutes (x ∷ xs) =  ≈-trans (cong∷ (insertion-sort-permutes xs))
                                            (insert-permutes x (insertion-sort xs))  

test =  ≈-fwd (insertion-sort-permutes (3 ∷ 1 ∷ 4 ∷ 1 ∷ 5 ∷ []))


-- Merge sort

evens : List ℕ → List ℕ
odds : List ℕ → List ℕ
   
evens [] = []
evens (x ∷ xs) = x ∷ odds xs

odds [] = []
odds (x ∷ xs) = evens xs


merge : List ℕ → List ℕ → List ℕ
merge [] ys = ys
merge (x ∷ xs) [] = x ∷ xs
merge (x ∷ xs) (y ∷ ys) with x ≤? y
... | yes _ = x ∷ merge xs (y ∷ ys)
... | no _  = y ∷ merge (x ∷ xs) ys 


{-# TERMINATING #-}
mergesort : List  ℕ → List ℕ
mergesort [] = []
mergesort (x ∷ []) = [ x ]
mergesort (x0 ∷ x1 ∷ xs) = merge (mergesort (x0 ∷ evens xs)) (mergesort (x1 ∷ odds xs))


-- Merge sort sorts

≤all-merge : (x : ℕ) → (ys zs : List ℕ) → x ≤all ys → x ≤all zs → x ≤all merge ys zs
≤all-merge x .[] zs [] qs = qs
≤all-merge x .(_ ∷ _) .[] (p ∷ ps) [] = p ∷ ps
≤all-merge x (y ∷ ys) (z ∷ zs) (p ∷ ps) (q ∷ qs) with y ≤? z
... | yes r =  p ∷ ≤all-merge x ys (z ∷ zs) ps (q ∷ qs) 
... | no r  = q ∷ ≤all-merge x (y ∷ ys) zs (p ∷ ps) qs  

merge-pres-sorted : (xs ys : List ℕ) → Sorted xs → Sorted ys → Sorted (merge xs ys)
merge-pres-sorted .[] ys [] qs = qs
merge-pres-sorted .(_ ∷ _) [] (p ∷ ps) qs = p ∷ ps
merge-pres-sorted (x ∷ xs) (y ∷ ys) (p ∷ ps) (q ∷ qs) with x ≤? y
... | yes r = ≤all-merge x xs (y ∷ ys) p (r ∷ ≤all-trans r q) ∷ merge-pres-sorted xs (y ∷ ys) ps (q ∷ qs)
... | no r  = let r' = ≤-total r 
              in ≤all-merge y (x ∷ xs) ys (r' ∷ ≤all-trans r' p) q  ∷ merge-pres-sorted (x ∷ xs) ys (p ∷ ps) qs 


{-# TERMINATING #-}
mergesort-sorts : (xs : List ℕ) → Sorted (mergesort xs)
mergesort-sorts [] = []
mergesort-sorts (x ∷ []) = [] ∷ []
mergesort-sorts (x0 ∷ x1 ∷ xs) =
   let exs = x0 ∷ evens xs
       oxs = x1 ∷ odds xs
   in merge-pres-sorted
        (mergesort exs) (mergesort oxs)
        (mergesort-sorts exs) (mergesort-sorts oxs) 


-- Trying proving that mergesorts permutes

