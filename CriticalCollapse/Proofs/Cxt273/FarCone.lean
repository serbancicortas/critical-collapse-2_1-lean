module

public import CriticalCollapse.Proofs.Cxt273.Y3Away
public import CriticalCollapse.Proofs.Cxt273.ConeLapseHolder
public import CriticalCollapse.Proofs.Cext206.C3Cone

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull YClass ZClass BdBondi Cext206
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, cone edge:
the Y3 datum away from its vertex gives the alpha Holder scalar third
jet, T0 gives the beta Holder log-lapse third jet, and the model radius
has zero fourth jet. Only the source closed-interval regularity is used. -/
theorem c3Upg_far_cone {Λ R α v0 v1 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hα : 1/2 < α ∧ α < 1) (hv0 : 0 < v0) (hv : v0 < v1) (hvR : v1 ≤ 2*R) :
    holderSemi1 α (Icc v0 v1) (iteratedDerivWithin 3 (fun v => φ (0,v)) (Icc v0 v1)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc v0 v1) (iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) (Icc v0 v1)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc v0 v1) (iteratedDerivWithin 4 (fun v => r (0,v)) (Icc v0 v1)) < ⊤ := by
  let I := Icc v0 v1
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  have hI := uniqueDiffOn_Icc hv
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' => hdev.2.2.2.2.1
    ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩
  have hdata : ∀ v ∈ I, r (0,v) = v/2 ∧ f v = d (v/2) := fun v hv' =>
    hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩
  have hreg := c3Upg_cone_regularity hdev hd.1 hv0.le hv hvR
  have hf : ContDiffOn ℝ 3 f I := hreg.1.snd.snd
  have hhalf := y3_model_cone_third_holder ⟨by linarith only [hα.1],hα.2.le⟩ hv0 hv hvR hd
  have hF : holderSemi1 α I (iteratedDerivWithin 3 f I) < ⊤ := by
    apply lt_of_le_of_lt (b := ENNReal.ofReal (holderSemi1 α I
      (iteratedDerivWithin 3 (fun v => d (v/2)) I)).toReal) _ ENNReal.ofReal_lt_top
    apply CextO2.holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [iteratedDerivWithin_congr (fun v hv' => (hdata v hv').2) hx,
      iteratedDerivWithin_congr (fun v hv' => (hdata v hv').2) hy]
    exact abs_sub_le_holderSemi1 hhalf.ne hx hy
  have hFβ := holder1_lower_finite (by linarith only [hα.1] : 0 ≤ α-1/2)
    (by linarith : α-1/2 ≤ α) hα.2.le hF
  have hω := hdev.2.2.2.2.2.1.2.2.1.log
    (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp).ne')
  have hfirst : ∀ t ∈ I, derivWithin w I t = t*(derivWithin f I t)^2 := by
    intro t ht
    have hwv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht) (hω.of_le (by norm_num)) ht hcone
    have hpv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht)
      (hdev.2.2.2.2.2.1.2.2.2.2.1.of_le (by norm_num)) ht hcone
    rw [← hwv,ctxPersP1_coneLogLapse hdev ⟨hv0.le.trans ht.1,ht.2.trans hvR⟩,hpv]
  have hW := third_lapse_holder hv (by linarith only [hα.2] : α-1/2 ≤ 1) hf hFβ hfirst
  have hr0 : ∀ x ∈ I, iteratedDerivWithin 4 (fun v => r (0,v)) I x = 0 := by
    intro x hx
    rw [iteratedDerivWithin_congr (fun v hv' => (hdata v hv').1) hx]
    have he : (fun v : ℝ => v/2) = (fun v => (1/2:ℝ)*id v) := by funext v; dsimp; ring
    rw [he,iteratedDerivWithin_const_mul_field,iteratedDerivWithin_id (h := hI) hx]
    norm_num
  have hR : holderSemi1 (α-1/2) I (iteratedDerivWithin 4 (fun v => r (0,v)) I) < ⊤ := by
    apply lt_of_le_of_lt (b := ENNReal.ofReal (0:ℝ)) _ ENNReal.ofReal_lt_top
    apply CextO2.holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [hr0 x hx,hr0 y hy]
    simp
  exact ⟨hF,hW,hR⟩

end CriticalCollapse.Cxt273
