module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies
public import CriticalCollapse.Proofs.MgEndB.Gronwall
public import CriticalCollapse.Proofs.MgEndB.Geometry

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgp282 Mgd230 Mgv242
open scoped NNReal

/-- Time comparison used in MG-PSIp: normalized
Bondi time is at most model time, by the source bound `0 < uB' ≤ 1`. -/
theorem bondi_time_le_model {k : ℕ} {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D)
    (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    {u : ℝ} (hu : u ∈ Ico 0 a) : uB D r u ≤ u := by
  have hs : Icc 0 u ⊆ Ico 0 a := fun _ ht => ⟨ht.1,ht.2.trans_lt hu.2⟩
  have hg := (mgBondiGauge hΛ hd ha hDp hv).1
  have hmono : MonotoneOn (fun t => t - uB D r t) (Icc 0 u) := by
    apply mono_convex' (convex_Icc 0 u)
    intro t ht
    have hh := hg t (hs ht)
    refine ⟨1 - 2 * partialV D r (t,t),?_,by linarith only [hh.2.2]⟩
    exact (hasDerivWithinAt_id t (Icc 0 u)).sub (hh.1.mono hs)
  have h := hmono ⟨le_rfl,hu.1⟩ ⟨hu.1,le_rfl⟩ hu.1
  have hz : uB D r 0 = 0 := by simp only [uB,intervalIntegral.integral_same]
  dsimp only at h
  rw [hz] at h
  linarith only [h]

/-- Graph node MG-PSIp: assemble the FULL
MG-PSIp#gronwall predecessor, retaining its cutoff inequality, both cutoff
bounds, separate slice/bulk limits and pointwise conclusion. The result is
the source constant 13, on the entire triangle and with the data-cone energy.
CG and C4 are the fixed nonnegative source constants, before choosing u. -/
theorem mgPsiPrime_of_gronwall {k : ℕ} {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (CG C4 : ℝ≥0) :
    let σ : ℝ := 1 / 100
    let I := psiSlice D r φ a σ 0 0
    ∀ (_MG_PSIP_GRONWALL :
      (∀ u ∈ Ico 0 a, ∃ e : ℝ → ℝ,
        Tendsto e (𝓝[>] 0) (𝓝 0) ∧
        (∀ ε ∈ Ioc 0 (r (u,a)),
          psiSlice D r φ a σ ε u + psiCutoffBulk D r φ a σ ε u / 12 ≤
            I + 25 * CG + e ε + C4 *
              ∫ s in (0 : ℝ)..uB D r u,
                psiSlice D r φ a σ ε (Function.invFunOn (uB D r) (Icc 0 a) s) ∧
          psiSlice D r φ a σ ε u ≤ (I + 25 * CG + e ε) * Real.exp (C4 * uB D r u) ∧
          psiCutoffBulk D r φ a σ ε u ≤
            12 * (I + 25 * CG + e ε) * Real.exp (C4 * uB D r u)) ∧
        Tendsto (fun ε => psiSlice D r φ a σ ε u) (𝓝[>] 0)
          (𝓝 (psiSlice D r φ a σ 0 u)) ∧
        Tendsto (fun ε => psiCutoffBulk D r φ a σ ε u) (𝓝[>] 0)
          (𝓝 (psiBulk D r φ a σ u))) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤
          Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a)) * q.2 ^ (-1 + σ / 2))),
    (∀ u ∈ Ico 0 a,
      psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
        13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
    (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤
        Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a)) * q.2 ^ (-1 + σ / 2)) := by
  intro σ I MG_PSIP_GRONWALL
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hI : 0 ≤ I := by
    have hp : (0,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨le_rfl,ha.le,le_rfl,ha⟩
    have hrad := (hd.2.2.2.2.2.2.1 _ (hDp hp)).1
    apply intervalIntegral.integral_nonneg hrad
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    positivity
  refine ⟨?_,MG_PSIP_GRONWALL.2⟩
  intro u hu
  obtain ⟨e,he,hcut,hs,hb⟩ := MG_PSIP_GRONWALL.1 u hu
  have hp : (u,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩
  have hrad : 0 < r (u,a) := by
    have hr := hd.2.2.2.2.2.2.1 _ (hDp hp)
    apply lt_of_le_of_ne hr.1
    intro hz
    have hh := hr.2.mp hz.symm
    exact hu.2.ne hh
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 (r (u,a)) := by
    filter_upwards [self_mem_nhdsWithin,
      ((eventually_lt_nhds hrad).filter_mono nhdsWithin_le_nhds)] with ε hε hεR
    exact ⟨hε,hεR.le⟩
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      psiSlice D r φ a σ ε u + psiCutoffBulk D r φ a σ ε u ≤
        13 * (I + 25 * CG + e ε) * Real.exp (C4 * uB D r u) := by
    filter_upwards [hevent] with ε hε
    have hh := hcut ε hε
    linarith only [hh.2.1,hh.2.2]
  have hlim := psi_cutoff_energy_limit hs hb he hbound
  have ht : uB D r u ≤ a := (bondi_time_le_model hΛ hd ha hDp hv hu).trans hu.2.le
  apply hlim.trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht C4.coe_nonneg))
    (by positivity)

end CriticalCollapse.MgEndB
