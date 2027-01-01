import BourbakiBoxSums.Basic

/-!
# Section 9.15: algebraic path-matrix core

This module proves the order-sensitive composition law used to split a path
at an intermediate state.  It does not assert the analytic recurrence or the
`6.55ʰ` bit-cost estimate; those remain part of the unfinished main theorem.
-/

namespace BourbakiBoxSums

universe u v

/-- Typed paths in a directed graph whose edges may carry data. -/
inductive Path {α : Type u} (edge : α → α → Type v) : α → α → Type (max u v) where
  | nil (a : α) : Path edge a a
  | cons {a b c : α} (e : edge a b) (p : Path edge b c) : Path edge a c

namespace Path

variable {α : Type u} {edge : α → α → Type v}

/-- Concatenation, preserving edge order. -/
def append {a b c : α} : Path edge a b → Path edge b c → Path edge a c
  | nil _, q => q
  | cons e p, q => cons e (append p q)

/-- Number of edges. -/
def length {a b : α} : Path edge a b → ℕ
  | nil _ => 0
  | cons _ p => p.length + 1

/-- Ordered product of edge weights in any monoid. -/
def product {R : Type*} [Monoid R] (w : ∀ {a b : α}, edge a b → R) :
    ∀ {a b : α}, Path edge a b → R
  | _, _, nil _ => 1
  | _, _, cons e p => w e * product w p

@[simp] theorem append_nil {a b : α} (p : Path edge a b) : append p (nil b) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [append, ih]

@[simp] theorem nil_append {a b : α} (p : Path edge a b) : append (nil a) p = p := rfl

theorem append_assoc {a b c d : α}
    (p : Path edge a b) (q : Path edge b c) (r : Path edge c d) :
    append (append p q) r = append p (append q r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [append, ih]

@[simp] theorem length_append {a b c : α} (p : Path edge a b) (q : Path edge b c) :
    (append p q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons e p ih => simp [append, length, ih, Nat.add_assoc, Nat.add_comm]

/-- The main matrix-multiplication identity: path products multiply in path order. -/
@[simp] theorem product_append {R : Type*} [Monoid R]
    (w : ∀ {a b : α}, edge a b → R) {a b c : α}
    (p : Path edge a b) (q : Path edge b c) :
    product w (append p q) = product w p * product w q := by
  induction p with
  | nil => simp [product]
  | cons e p ih => simp [append, product, ih, mul_assoc]

end Path

/-- The three local states in the one-parameter recurrence. -/
inductive WindowState where
  | zero
  | plus
  | minus
deriving DecidableEq, Repr

/-- A state of the `h`-coordinate recurrence. -/
abbrev MomentState (h : ℕ) := Fin h → WindowState

/-- An edge changes one zero coordinate to `+` or `−`. -/
inductive MomentEdge {h : ℕ} : MomentState h → MomentState h → Type where
  | flip (σ : MomentState h) (j : Fin h) (hj : σ j = WindowState.zero)
      (s : WindowState) (hs : s ≠ WindowState.zero) :
      MomentEdge σ (Function.update σ j s)

/-- A path of recurrence states, with ordered matrix edges. -/
abbrev MomentPath {h : ℕ} (σ τ : MomentState h) := Path MomentEdge σ τ

end BourbakiBoxSums
