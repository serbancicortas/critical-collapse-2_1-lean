module

public import CriticalCollapse.Proofs.Znorm186.LowerSemicontinuity
public import CriticalCollapse.Proofs.ReadyD179.Consts
public import CriticalCollapse.Proofs.GtCt14b.Ball

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat GtCt14 Filter Topology
open scoped ENNReal

/-- Graph node C3X-H2: the landed uniform-jet
convergence implies convergence of every ordered within-domain word. -/
theorem uniformJetLimit_flatWord {D : Set (ℝ × ℝ)}
    (w : List Bool) {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : UniformJetLimit w.length D fs f) :
    UniformJetLimit 0 D (fun n => flatWordDerivative D w (fs n)) (flatWordDerivative D w f) := by
  induction w generalizing fs f with
  | nil => exact h
  | cons b w ih =>
    have h' : UniformJetLimit (w.length+1) D fs f := by simpa only [List.length_cons,Nat.add_comm] using h
    have htail := ih (h'.pd b)
    cases b <;> exact htail

/-- Graph node C3X-H2: Z₂ bounds pass to the
actual landed C³×C²×C² jet limit, with no loss in the constant.
This includes the sum over the three rows, rather than three separate
applications with an inflated common constant. -/
theorem c3xH2_limit {D : Set (ℝ × ℝ)} {α : ℝ} {Xs : ℕ → Triple} {X : Triple}
    {C : ℝ≥0∞} (hlim : TripleJetLimit D Xs X)
    (hC : ∀ n, zTwo α D (Xs n) ≤ C) : zTwo α D X ≤ C := by
  let W : Fin 3 → Type := fun k => Fin (if k = 0 then 3 else 2) → Bool
  let jets := fun (Y : Triple) (k : Fin 3) (w : W k) =>
    flatWordDerivative D (List.ofFn w) (if k = 0 then Y.1 else if k = 1 then Y.2.1 else Y.2.2)
  have hsum (Y : Triple) : (∑ k : Fin 3, ⨆ w : W k, zSemi α D (jets Y k w)) = zTwo α D Y := by
    simp [jets,W,zTwo,zTop,Fin.sum_univ_succ,add_assoc]
  have hconv : ∀ k (w : W k) p, p ∈ D →
      Tendsto (fun n => jets (Xs n) k w p) atTop (𝓝 (jets X k w p)) := by
    intro k w p hp
    fin_cases k
    · have hj := uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).1) (f := X.1) (by simpa [W] using hlim.1)
      simpa [jets] using hj.at hp
    · have hj := uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).2.1) (f := X.2.1) (by simpa [W] using hlim.2.1)
      simpa [jets] using hj.at hp
    · have hj := uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).2.2) (f := X.2.2) (by simpa [W] using hlim.2.2)
      simpa [jets] using hj.at hp
  have hbound : ∀ᶠ n in atTop, ∑ k : Fin 3, ⨆ w : W k, zSemi α D (jets (Xs n) k w) ≤ C :=
    Eventually.of_forall fun n => by rw [hsum]; exact hC n
  have hout := zSemi_sum_iSup_le_of_tendstoOn (W := W) (l := atTop) (α := α) (Ω := D)
    Finset.univ hconv hbound
  rw [hsum] at hout
  exact hout

end CriticalCollapse.Znorm186
