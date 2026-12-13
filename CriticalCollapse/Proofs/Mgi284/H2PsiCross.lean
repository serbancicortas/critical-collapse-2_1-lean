module

public import CriticalCollapse.Proofs.Mgi284.H2WeightedCs
public import CriticalCollapse.Proofs.Mgi284.H2Moment

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L514: weighted Cauchy–Schwarz
and the higher-moment bound for a continuous psi jet and either energy derivative.
This analytic helper's bulk inputs are discharged in the model application. -/
theorem mgH2_psi_cross_energy {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {J f : ℝ × ℝ → ℝ} {B L E : ℝ}
    (hJ : ContinuousOn J (bondiImage D r a)) (hf : ContinuousOn f (bondiImage D r a))
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hbulkJ : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * J (s,y) ^ 2) ≤ B ^ 2)
    (hbulkf : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * f (s,y) ^ 2) ≤
        L * r (u₀,a) * E ^ 2) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁,
        y ^ (2 + ρ / 2) * |J (s,y)| * |f (s,y)|) ≤
      B * Real.sqrt L * r (u₀,a) ^ (2 + ρ) * E := by
  let rs := r (u₀,a)
  let g := fun q : ℝ × ℝ => q.2 ^ (2 + 3 * ρ / 2) * |f q|
  have hg : ContinuousOn g (bondiImage D r a) :=
    (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))).mul hf.abs
  have hcs := mgH2_weighted_bulk_cs hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hJ.abs hg
  simp only [sq_abs] at hcs
  have heq1 := mgH1Imp_iterated_congr hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (F := fun q => q.2 ^ (-ρ) * (|J q| * g q))
    (G := fun q => q.2 ^ (2 + ρ / 2) * |J q| * |f q|) (fun q _ hq => by
      have hp : q.2 ^ (-ρ) * q.2 ^ (2 + 3 * ρ / 2) = q.2 ^ (2 + ρ / 2) := by
        rw [← Real.rpow_add hq]; congr 1; ring
      dsimp only [g]; rw [← hp]; ring)
  have heq2 := mgH1Imp_iterated_congr hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (F := fun q => q.2 ^ (-ρ) * g q ^ 2)
    (G := fun q => q.2 ^ (4 + 2 * ρ) * f q ^ 2) (fun q _ hq => by
      have hp : q.2 ^ (-ρ) * (q.2 ^ (2 + 3 * ρ / 2)) ^ 2 = q.2 ^ (4 + 2 * ρ) := by
        rw [← Real.rpow_natCast (q.2 ^ (2 + 3 * ρ / 2)) 2,← Real.rpow_mul hq.le,
          ← Real.rpow_add hq]
        congr 1; norm_num only [Nat.cast_ofNat]; ring
      dsimp only [g]; rw [mul_pow,sq_abs,← mul_assoc,hp])
  rw [heq1,heq2] at hcs
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hmn : 0 ≤ ∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (4 + 2 * ρ) * f (s,y) ^ 2 := by
    apply intervalIntegral.integral_nonneg hs01
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    exact intervalIntegral.integral_nonneg (hR.1 t ht).2.1 (fun y hy => mul_nonneg (Real.rpow_nonneg hy.1 _) (sq_nonneg _))
  have hmom := (mgH2_bulk_moment_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hf).trans
    (mul_le_mul_of_nonneg_left hbulkf (Real.rpow_nonneg (hr₁.1.le.trans hr₁.2) _))
  have hh := hcs.trans (mul_le_mul hbulkJ hmom hmn (sq_nonneg B))
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hp : rs ^ (3 + 2 * ρ) * rs = (rs ^ (2 + ρ)) ^ 2 := by
    rw [← Real.rpow_add_one' hrs.le (by linarith),← Real.rpow_natCast (rs ^ (2 + ρ)) 2,
      ← Real.rpow_mul hrs.le]
    congr 1; norm_num only [Nat.cast_ofNat]; ring
  have hz : 0 ≤ B * Real.sqrt L * rs ^ (2 + ρ) * E := by positivity
  have hzsq : (B * Real.sqrt L * rs ^ (2 + ρ) * E) ^ 2 =
      B ^ 2 * (rs ^ (3 + 2 * ρ) * (L * rs * E ^ 2)) := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL,← hp]; ring
  rw [← hzsq] at hh
  nlinarith only [hh,hz]

end CriticalCollapse.Mgi284
