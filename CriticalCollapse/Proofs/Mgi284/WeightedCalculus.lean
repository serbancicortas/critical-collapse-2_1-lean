module

public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

section
variable {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
  {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
  (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
  {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)

include hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v

/-- Graph node `MG-H1-IMP#weighted-energy`:
centre values do not affect the iterated radial integrals on a truncation. -/
theorem mgH1Imp_iterated_congr {F G : ℝ × ℝ → ℝ}
    (hFG : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = G q) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y)) =
    ∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, G (s,y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le hs01] at hs
  obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
  have hh := (generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht
  refine intervalIntegral.integral_congr_uIoo (fun y hy => ?_)
  rw [uIoo_of_le hh.2.1] at hy
  obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1.le,hy.2.le.trans hh.2.2.2⟩
  exact hFG (uB D r t,y) ⟨(t,v),hp,he⟩ hy.1

/-- Graph node `MG-H1-IMP#weighted-energy`:
linearity of the signed weighted iterated integrals. Integrability is proved
from continuity of the unweighted factors and ρ<1. -/
theorem mgH1Imp_weighted_bulk_linear {F G : ℝ × ℝ → ℝ}
    (hρ : ρ < 1) (hF : ContinuousOn F (bondiImage D r a))
    (hG : ContinuousOn G (bondiImage D r a)) (c d : ℝ) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁,
        y ^ (-ρ) * (c * F (s,y) + d * G (s,y))) =
      c * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * F (s,y)) +
      d * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * G (s,y)) := by
  have hFi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hF (fun _ _ _ => rfl)
  have hGi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hG (fun _ _ _ => rfl)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hFi.const_mul c) (hGi.const_mul d)]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le hs01] at hs
  obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have hiF := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hF (fun _ _ _ => rfl) ht
  have hiG := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hG (fun _ _ _ => rfl) ht
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hiF.const_mul c) (hiG.const_mul d)]
  exact intervalIntegral.integral_congr (fun y _ => by ring)

/-- Graph node `MG-H1-IMP#weighted-energy`:
monotonicity of the weighted double integrals, with centre-singular densities
whose unweighted factors are continuous. -/
theorem mgH1Imp_weighted_double_mono {F G Fext Gext : ℝ × ℝ → ℝ}
    (hρ : ρ < 1)
    (hFc : ContinuousOn Fext (bondiImage D r a))
    (hFeq : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = q.2 ^ (-ρ) * Fext q)
    (hGc : ContinuousOn Gext (bondiImage D r a))
    (hGeq : ∀ q ∈ bondiImage D r a, 0 < q.2 → G q = q.2 ^ (-ρ) * Gext q)
    (hle : ∀ t ∈ Icc u₀ u₁, ∀ y ∈ Ioo 0 (generatorRadius hd hDp hv hu (uB D r t) r₁),
      F (uB D r t,y) ≤ G (uB D r t,y)) :
    (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y)) ≤
      ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, G (s,y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hFi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ hFc hFeq
  have hGi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ hGc hGeq
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  refine intervalIntegral.integral_mono_on hs01 hFi hGi (fun s hs => ?_)
  obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have hiF := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ hFc hFeq ht
  have hiG := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ hGc hGeq ht
  exact intervalIntegral.integral_mono_on_of_le_Ioo (hR.1 t ht).2.1 hiF hiG (hle t ht)

end
end CriticalCollapse.Mgi284
