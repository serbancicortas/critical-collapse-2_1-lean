module

public import CriticalCollapse.Proofs.Ri211.EnergyFinite
public import CriticalCollapse.Proofs.Ri211.Absorption

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/--: the set of normalized source fluxes over the
punctured compact centre triangle. The centre is excluded exactly as in the
source supremum, and the error f uses the within-D null derivatives. -/
def energyRatios (D : Set (ℝ × ℝ)) (f r : ℝ × ℝ → ℝ) (δ u v : ℝ) : Set ℝ :=
  {x | ∃ q ∈ centreTriangle u v, q.1 < q.2 ∧ x = energy D f q/(r q*|q.1|^δ)}

/-- Graph node RIA-ES: the actual source supremum
is nonnegative and controls every flux on the compact triangle, including
its centre boundary. Finiteness is proved from the solution, not assumed. -/
theorem riaEs_supremum_control {D : Set (ℝ × ℝ)} {u v Λ c δ : ℝ}
    (huv : u < v) (hv : v < 0) (hδ : 0 ≤ δ)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hΛ : Λ ≤ 0)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-phi c q
    let M := sSup (energyRatios D f r δ u v)
    0 ≤ M ∧ ∀ q ∈ centreTriangle u v, energy D f q ≤ M*(r q*|q.1|^δ) := by
  intro f M
  obtain ⟨B,hB,hbound⟩ := riaEs_finite huv hv hδ hs hΛ hdata hD0 hsub
  have hbd : BddAbove (energyRatios D f r δ u v) := by
    refine ⟨B,?_⟩
    rintro x ⟨q,hq,hlt,rfl⟩
    exact (hbound q hq hlt).2
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hrootR : energy D f (u,v)/(r (u,v)*|u|^δ) ∈ energyRatios D f r δ u v :=
    ⟨(u,v),hroot,huv,rfl⟩
  have hM : 0 ≤ M := ((hbound (u,v) hroot huv).1).trans (le_csSup hbd hrootR)
  refine ⟨hM,?_⟩
  intro q hq
  by_cases he : q.1 = q.2
  · have heq : q = (q.1,q.1) := Prod.ext rfl he.symm
    rw [heq]
    have hr0 := (hdata.1 (q.1,q.1) (hsub ⟨hq.1,le_rfl,hq.2.1.trans hq.2.2⟩)).2.mpr rfl
    simp [energy,hr0]
  · have hlt : q.1 < q.2 := lt_of_le_of_ne hq.2.1 he
    have hmem : energy D f q/(r q*|q.1|^δ) ∈ energyRatios D f r δ u v :=
      ⟨q,hq,hlt,rfl⟩
    have hle : energy D f q/(r q*|q.1|^δ) ≤ M := le_csSup hbd hmem
    have hrq : 0 < r q := by
      have hh := hdata.1 q (hsub hq)
      exact lt_of_le_of_ne hh.1 (fun hz => he (hh.2.mp hz.symm))
    have huq : q.1 < 0 := (hq.2.1.trans hq.2.2).trans_lt hv
    exact (div_le_iff₀ (mul_pos hrq (Real.rpow_pos_of_pos (abs_pos.mpr huq.ne) _))).1 hle

/-- Graph node RIA-ES: apply the exact source absorption
constant to the genuine normalized-energy supremum. This lemma isolates the
remaining Step 2 majorant rather than treating it as a node hypothesis. -/
theorem riaEs_absorb_supremum {D : Set (ℝ × ℝ)} {u v Λ c δ B : ℝ}
    (huv : u < v) (hv : v < 0) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hΛ : Λ ≤ 0)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D)
    (hStep : let f := fun q => φ q-phi c q
      let M := sSup (energyRatios D f r δ u v)
      ∀ q ∈ centreTriangle u v, q.1 < q.2 →
        energy D f q ≤ ((3/8)*M+B*Real.sqrt M)*(r q*|q.1|^δ)) :
    energy D (fun q => φ q-phi c q) (u,v) ≤ 4*B^2*(r (u,v)*|u|^δ) := by
  let f := fun q => φ q-phi c q
  let S := energyRatios D f r δ u v
  let M := sSup S
  obtain ⟨C,hC,hfinite⟩ := riaEs_finite huv hv hδ hs hΛ hdata hD0 hsub
  have hbd : BddAbove S := ⟨C,by
    rintro x ⟨q,hq,hlt,rfl⟩
    exact (hfinite q hq hlt).2⟩
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hne : S.Nonempty := ⟨energy D f (u,v)/(r (u,v)*|u|^δ),(u,v),hroot,huv,rfl⟩
  have hpos : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨q,hq,hlt,rfl⟩
    exact (hfinite q hq hlt).1
  have hineq : ∀ x ∈ S, x ≤ (3/8)*M+B*Real.sqrt M := by
    rintro x ⟨q,hq,hlt,rfl⟩
    have hrq : 0 < r q := by
      have hh := hdata.1 q (hsub hq)
      exact lt_of_le_of_ne hh.1 (fun hz => hlt.ne (hh.2.mp hz.symm))
    have huq : q.1 < 0 := (hq.2.1.trans hq.2.2).trans_lt hv
    exact (div_le_iff₀ (mul_pos hrq (Real.rpow_pos_of_pos (abs_pos.mpr huq.ne) _))).2 (hStep q hq hlt)
  have hM := (riaEs_supremum_absorption hne hbd hpos hB hineq).2
  have hcontrol := (riaEs_supremum_control huv hv hδ hs hΛ hdata hD0 hsub).2 (u,v) hroot
  have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ r (u,v)*|u|^δ by
    exact mul_nonneg (hdata.1 _ (hsub hroot)).1 (Real.rpow_nonneg (abs_nonneg u) δ))
  exact hcontrol.trans hm

end CriticalCollapse.Ri211
