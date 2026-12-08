-- NAME OF STUDENT: Hallgrímur Jón Þórhallsson

-- Assignment 3, ICAP, autumn 2026, deadline Fri 11 Dec 2026 23:59

module Assignment3 where

open import Bool
open import Nat
open import List 
open import BST 
open import PropositionalEquality
open import Logic


-- 1.

{- 
Here is a version of insert (from BST) that also inserts duplicates
into a tree.  
-}

insertD : ℕ → Tree → Tree
insertD n lf = lf ◁ n ▷ lf
insertD n (l ◁ m ▷ r) with comp n m
insertD n (l ◁ m ▷ r) | lt _ _ = insertD n l ◁ m ▷ r
-- the only difference from insert is in the next line
insertD n (l ◁ .n ▷ r) | eq = (l ◁ n ▷ lf) ◁ n ▷ r
insertD n (l ◁ m ▷ r) | gt _ _ = l ◁ m ▷ insertD n r


{- 
Prove that insert-d takes a binary search tree into a binary
search tree.  

For this you only need to modify the corresponding proofs 
about insert.
-}

insertD-All : {P : ℕ → Set} → {n : ℕ} → {t : Tree} → P n → All P t → All P (insertD n t)
insertD-All np lfA = brA lfA np lfA
insertD-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) with comp n m
insertD-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) | lt n≠m n<m = brA (insertD-All np lp) mp rp
-- the only difference from insert-All is in the next line
insertD-All {_} {.m} {_ ◁ m ▷ _} np (brA lp mp rp) | eq = {!!} 
insertD-All {_} {n} {_ ◁ m ▷ _} np (brA lp mp rp) | gt n≠m n>m = brA lp mp (insertD-All np rp) 

insertD-pres-BS : {n : ℕ} → {t : Tree} → BS t → BS (insertD n t)
insertD-pres-BS {n} {.lf} lfB = brB lfA lfA lfB lfB
insertD-pres-BS {n} {l ◁ m ▷ r} (brB l≤m r≥m lB rB) with comp n m
insertD-pres-BS {n} {l ◁ m ▷ r} (brB l≤m r≥m lB rB) | lt n≠m n≤m = brB (insertD-All n≤m l≤m) r≥m (insertD-pres-BS lB) rB
-- the only difference from insert-pres-BS is in the next line
insertD-pres-BS {.m} {l ◁ m ▷ r} (brB l≤m r≥m lB rB) | eq = {!!}
insertD-pres-BS {n} {l ◁ m ▷ r} (brB l≤m r≥m lB rB) | gt n≠m n≥m = brB l≤m (insertD-All n≥m r≥m) lB (insertD-pres-BS rB) 


-- 2.

{-
Define a function turning a list into a tree by inserting
its elements.

Show that the tree built in this way is a binary search tree.
-}

list2tree : List ℕ → Tree
list2tree xs = {!!} 

list2tree-BS : (xs : List ℕ) → BS (list2tree xs)
list2tree-BS xs = {!!}


-- 3.

{-
Here is a definition of sortedness of list, ever so slightly different from 
that in Sorting.agda. 

It relies on a general AllL instead of the more specific _≤all_. 
Otherwise it is the same. 
-}

data AllL {A : Set} (P : A → Set) : List A → Set where
  []A : AllL P []
  _∷A_ : {x : A} → {xs : List A} → P x → AllL P xs → AllL P (x ∷ xs) 

data Sorted : List ℕ → Set where
  []S : Sorted []
  _∷S_ : {x : ℕ} → {xs : List ℕ} → AllL (_≤_ x) xs → Sorted xs → Sorted (x ∷ xs)

{-
Prove if all values in two lists satisfy a property, 
the also do all values in their concatenation.
-}

++-all : {P : ℕ → Set} → {xs ys : List ℕ} →
                            AllL P xs → AllL P ys → AllL P (xs ++ ys)
++-all {_} {xs} {ys} ps qs = {!!}

{-
Prove that concatenating two sorted list gives a sorted list 
if all values in the first nonstrictly smaller than all values in the second.
-}

++-pres-sorted : {xs ys : List ℕ} → AllL (λ x → AllL (_≤_ x) ys) xs →
                            Sorted xs → Sorted ys → Sorted (xs ++ ys)
++-pres-sorted {xs} {ys} ps qs rs = {!!}


-- 4.

{-
Define in-order traversal of a tree.
-}

traverse : Tree → List ℕ
traverse t = {!!} 

{-
Show that if all values in a tree have property, then so do all values 
in its traversal.
-}

traverse-pres-all : {P : ℕ → Set} → {t : Tree} →
                                 All P t → AllL P (traverse t)
traverse-pres-all {_} {t} p = {!!}


{- 
Show that if a tree is a binary search tree, then its in-order traversal 
is sorted.
-}

lemma1 :  {x m : ℕ} → {r : List ℕ} → x ≤ m → AllL (_≤_ m) r → AllL (_≤_ x) r 
lemma1 p []A = []A
lemma1 p (q ∷A qs) = ≤-trans p q ∷A lemma1 p qs 

lemma2 : {m : ℕ} → {l r : List ℕ} →
            AllL (_≤ m) l → AllL (_≥ m) r → AllL (λ x → AllL (_≤_ x) (m ∷ r)) l
lemma2 []A qs = []A
lemma2 (p ∷A ps) qs = (p ∷A lemma1 p qs) ∷A lemma2 ps qs              

traverse-bs2sorted : {t : Tree} → BS t → Sorted (traverse t)
traverse-bs2sorted {t} p = {!!} 


-- 5.

{-
Tree sort of a list is defined like this.
-}

treesort : List ℕ → List ℕ
treesort xs = traverse (list2tree xs)

{-
Prove that treesort sorts.
-}

treesort-sorts : (xs : List ℕ) → Sorted (treesort xs)
treesort-sorts xs = {!!} 

