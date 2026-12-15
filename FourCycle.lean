import Std

/-!
A finite core of the moving-target argument. Weights can be taken rational
because each prime in the finite set has weight 1/(p-1).
Inputs include the size bound on the integer cycle from the real intervals
and Bézout certificates for the relevant gcds. No analytic estimates are
formalized here.
-/
namespace MovingTarget

abbrev Weights := List (Int × Rat)

def total : Weights → Rat
  | [] => 0
  | (_, w) :: xs => w + total xs

def miss (z : Int) : Weights → Rat
  | [] => 0
  | (p, w) :: xs => (if p ∣ z then 0 else w) + miss z xs

theorem cover (xs : Weights) (z u v t : Int)
    (pos : ∀ pw ∈ xs, 0 ≤ pw.2)
    (none : ∀ pw ∈ xs, ¬(pw.1 ∣ z ∧ pw.1 ∣ u ∧ pw.1 ∣ v ∧ pw.1 ∣ t)) :
    total xs ≤ miss z xs + miss u xs + miss v xs + miss t xs := by
  induction xs with
  | nil => simp only [total, miss]; grind
  | cons pw xs ih =>
    obtain ⟨p,w⟩ := pw
    have hw : 0 ≤ w := pos (p,w) (by simp)
    have hn : ¬(p ∣ z ∧ p ∣ u ∧ p ∣ v ∧ p ∣ t) := none (p,w) (by simp)
    have hx := ih (fun x h => pos x (List.mem_cons_of_mem _ h))
      (fun x h => none x (List.mem_cons_of_mem _ h))
    simp only [total, miss]
    split <;> split <;> split <;> split <;> grind

def cyc (a c b d z u v t : Int) : Int := c*(d*z-b*u)-a*(d*v-b*t)

theorem markedCycle (xs : Weights) (a c b d z u v t : Int)
    (pos : ∀ pw ∈ xs, 0 ≤ pw.2)
    (hz : 10 * miss z xs < total xs) (hu : 10 * miss u xs < total xs)
    (hv : 10 * miss v xs < total xs) (ht : 10 * miss t xs < total xs)
    (big : ∀ pw ∈ xs, (cyc a c b d z u v t).natAbs < pw.1.natAbs) :
    cyc a c b d z u v t = 0 := by
  have hex : ∃ pw ∈ xs, pw.1 ∣ z ∧ pw.1 ∣ u ∧ pw.1 ∣ v ∧ pw.1 ∣ t := by
    apply Classical.byContradiction
    intro h
    have he := cover xs z u v t pos (fun pw hmem hall => h ⟨pw,hmem,hall⟩)
    have hp : 0 ≤ total xs := by
      suffices ∀ ys : Weights, (∀ pw ∈ ys, 0 ≤ pw.2) → 0 ≤ total ys from this xs pos
      intro ys
      induction ys with
      | nil => simp [total]
      | cons pw ys ih =>
        obtain ⟨p,w⟩ := pw
        intro hpos
        have h1 : 0 ≤ w := hpos (p,w) (by simp)
        have h2 := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        simp only [total]
        grind
    grind
  obtain ⟨pw, hmem, h1, h2, h3, h4⟩ := hex
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ (big pw hmem)
  exact Int.dvd_sub
    (Int.dvd_mul_of_dvd_right (Int.dvd_sub (Int.dvd_mul_of_dvd_right h1)
      (Int.dvd_mul_of_dvd_right h2)))
    (Int.dvd_mul_of_dvd_right (Int.dvd_sub (Int.dvd_mul_of_dvd_right h3)
      (Int.dvd_mul_of_dvd_right h4)))

theorem cancelUnit (a b x : Int) (unit : ∃ i j : Int, i*a+j*b = 1)
    (h : b ∣ a*x) : b ∣ x := by
  obtain ⟨i,j,hij⟩ := unit
  obtain ⟨k,hk⟩ := h
  refine ⟨i*k+j*x, ?_⟩
  calc
    x = (i*a+j*b)*x := by rw [hij, Int.one_mul]
    _ = i*(a*x)+b*(j*x) := by grind
    _ = b*(i*k+j*x) := by rw [hk]; grind

theorem labelCongruence (a c b d z u v t x y g : Int)
    (ha : ∃ i j : Int, i*a+j*b = 1) (hc : ∃ i j : Int, i*c+j*b = 1)
    (hg : g ≠ 0) (hdiv : g ∣ b) (hbez : ∃ i j : Int, i*b + j*d = g)
    (hx : b ∣ z-a*x) (hy : b ∣ v-c*y)
    (hz : cyc a c b d z u v t = 0) :
    x % (b/g) = y % (b/g) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  have h1 : b ∣ a*(c*(d*(x-y))) := by
    refine ⟨c*u-a*t-c*d*k+a*d*l, ?_⟩
    have h2 : z = b*k + a*x := by omega
    have h3 : v = b*l + c*y := by omega
    unfold cyc at hz
    rw [h2, h3] at hz
    grind
  have h2 := cancelUnit c b _ hc (cancelUnit a b _ ha h1)
  obtain ⟨i,j,hij⟩ := hbez
  have h3 : b ∣ g * (x-y) := by
    rw [← hij, Int.add_mul, Int.mul_assoc j]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_left i b))
      (Int.dvd_mul_of_dvd_right h2)
  have h4 : g * (b/g) ∣ g * (x-y) := by rw [Int.mul_ediv_cancel' hdiv]; exact h3
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_of_mul_dvd_mul_left hg h4))

#print axioms markedCycle
#print axioms labelCongruence
end MovingTarget
