module

public import CriticalCollapse.Proofs.CextO2.ConeLapse

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt BdBondi

/-- Graph node C3-UPG#far-rectangle, left-edge regularity (GT-06): C³ area data give the exact C³ tangential tuple and
C⁴ radius trace on every nondegenerate cone interval. The logarithmic
lapse gains its third derivative from omega' = v(phi')², within the cone. -/
theorem c3Upg_cone_regularity {Λ R v₀ v₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hv₀ : 0 ≤ v₀) (hv : v₀ < v₁) (hvR : v₁ ≤ 2*R) :
    ContDiffOn ℝ 3 (fun v => (r (0,v),Real.log (Ω (0,v)),φ (0,v))) (Icc v₀ v₁) ∧
      ContDiffOn ℝ 4 (fun v => r (0,v)) (Icc v₀ v₁) := by
  let I := Icc v₀ v₁
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  have hI := uniqueDiffOn_Icc hv
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' =>
    hdev.2.2.2.2.1 ⟨rfl,hv₀.trans hv'.1,hv'.2.trans hvR⟩
  have hdata : ∀ v ∈ I, r (0,v) = v/2 ∧ f v = d (v/2) :=
    fun v hv' => hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv₀.trans hv'.1,hv'.2.trans hvR⟩
  have hhalf : MapsTo (fun v : ℝ => v/2) I (Icc 0 R) := by
    intro v hv'
    constructor <;> linarith [hv'.1,hv'.2]
  have hf : ContDiffOn ℝ 3 f I :=
    (hd.comp (by fun_prop) hhalf).congr (fun v hv' => (hdata v hv').2)
  have hr4 : ContDiffOn ℝ 4 (fun v => r (0,v)) I :=
    (show ContDiffOn ℝ 4 (fun v : ℝ => v/2) I by fun_prop).congr (fun v hv' => (hdata v hv').1)
  have hs := hdev.2.2.2.2.2.1
  have hω := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hw : ContDiffOn ℝ 2 w I := hω.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hdf : ContDiffOn ℝ 2 (derivWithin f I) I := hf.derivWithin hI (by norm_num)
  have ew : ∀ t ∈ I, derivWithin w I t = t*(derivWithin f I t)^2 := by
    intro t ht
    have hωv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht)
      (hω.of_le (by norm_num)) ht hcone
    have hφv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht)
      (hs.2.2.2.2.1.of_le (by norm_num)) ht hcone
    rw [← hωv,ctxPersP1_coneLogLapse hdev ⟨hv₀.trans ht.1,ht.2.trans hvR⟩,hφv]
  have hw3 : ContDiffOn ℝ 3 w I := by
    change ContDiffOn ℝ ((2 : WithTop ℕ∞)+1) w I
    rw [contDiffOn_succ_iff_derivWithin hI]
    exact ⟨hw.differentiableOn (by norm_num),by simp,
      (contDiffOn_id.mul (hdf.pow 2)).congr ew⟩
  exact ⟨(hr4.of_le (by norm_num)).prodMk (hw3.prodMk hf),hr4⟩

end CriticalCollapse.Cext206
