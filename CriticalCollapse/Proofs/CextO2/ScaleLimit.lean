module

public import CriticalCollapse.Proofs.CextO.PersistenceBounds

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt ZClass

/-- Graph node GT-CT-PERS-L#J-closed, scaling geometry
: the linear rho-t chart commutes with dilation. -/
theorem rhoTInv_smul (s : ℝ) (x : ℝ × ℝ) : rhoTInv (s • x) = s • rhoTInv x := by
  ext <;> simp [rhoTInv,smul_eq_mul] <;> ring

/-- Graph node GT-CT-PERS-L#J-closed, scaling geometry
: the source Euclidean distance scales by a
nonnegative dilation, preserving every weighted admissibility condition. -/
theorem zDist_smul {s : ℝ} (hs : 0 ≤ s) (x y : ℝ × ℝ) :
    zDist (s • x) (s • y) = s*zDist x y := by
  have he : zDist (s • x) (s • y)^2 = (s*zDist x y)^2 := by
    simp only [mul_pow,zDist_sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  nlinarith [zDist_nonneg (s • x) (s • y), zDist_nonneg x y,
    mul_nonneg hs (zDist_nonneg x y)]

/-- Graph node GT-CT-PERS-L#J-closed, scaling geometry
: dilation by s in [0,1] sends the closed truncated
triangle at b to the triangle at sb. -/
theorem smul_mem_truncatedTriangle {b s : ℝ} {x : ℝ × ℝ}
    (hs : 0 ≤ s) (hx : x ∈ rhoTDomain (centreTriangle 0 b)) :
    s • x ∈ rhoTDomain (centreTriangle 0 (s*b)) := by
  change rhoTInv (s • x) ∈ centreTriangle 0 (s*b)
  rw [rhoTInv_smul]
  change 0 ≤ s*(rhoTInv x).1 ∧ s*(rhoTInv x).1 ≤ s*(rhoTInv x).2 ∧ s*(rhoTInv x).2 ≤ s*b
  exact ⟨mul_nonneg hs hx.1,mul_le_mul_of_nonneg_left hx.2.1 hs,
    mul_le_mul_of_nonneg_left hx.2.2 hs⟩

/-- Graph node GT-CT-PERS-L#J-closed, scaling geometry
: for each point of a truncated triangle the whole
inward scaling path lies in that same closed triangle. -/
theorem scalePath_mapsTo {b : ℝ} (hb : 0 ≤ b) {x : ℝ × ℝ}
    (hx : x ∈ rhoTDomain (centreTriangle 0 b)) :
    MapsTo (fun s : ℝ => s • x) (Icc 0 1) (rhoTDomain (centreTriangle 0 b)) := by
  intro s hs
  have hh := smul_mem_truncatedTriangle hs.1 hx
  exact ⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_of_le_one_left hb hs.2)⟩

/-- Graph node GT-CT-PERS-L#J-closed, limit of quotients
: a pairwise inequality on every inward scaling
passes to the endpoint by continuity on the closed scaling interval. -/
theorem le_at_one_of_scaling {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ s ∈ Ioo 0 1, f s ≤ g s) : f 1 ≤ g 1 := by
  have hcl : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨by norm_num,le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl
    ((hf 1 ⟨by norm_num,le_rfl⟩).mono Ioo_subset_Icc_self)
    ((hg 1 ⟨by norm_num,le_rfl⟩).mono Ioo_subset_Icc_self) h

/-- Graph node GT-CT-PERS-L#J-closed, limit of quotients
: continuous functions on a closed truncated triangle
are continuous along every inward scaling, including the endpoint. -/
theorem continuousOn_scalePath {b : ℝ} (hb : 0 ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    {x : ℝ × ℝ} (hx : x ∈ rhoTDomain (centreTriangle 0 b)) :
    ContinuousOn (fun s : ℝ => f (s • x)) (Icc 0 1) :=
  hf.comp (continuous_id.smul continuous_const).continuousOn (scalePath_mapsTo hb hx)

/-- Graph node GT-CT-PERS-L#J-closed, limit of quotients
: uniform point bounds on all smaller scaling paths
extend to every point of the closed endpoint triangle. -/
theorem abs_bound_of_scaling {b C : ℝ} (hb : 0 ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (hbound : ∀ x ∈ rhoTDomain (centreTriangle 0 b), ∀ s : ℝ, s ∈ Ioo 0 1 → |f (s • x)| ≤ C) :
    ∀ x ∈ rhoTDomain (centreTriangle 0 b), |f x| ≤ C := by
  intro x hx
  have hh := le_at_one_of_scaling (f := fun s => |f (s • x)|) (g := fun _ => C)
    (continuousOn_scalePath hb hf hx).abs continuousOn_const (fun s hs => hbound x hx s hs)
  simpa only [Pi.sub_apply,one_smul] using hh

/-- Graph node GT-CT-PERS-L#J-closed, limit of quotients
: uniform Holder inequalities on inward scaling
paths extend to the entire closed endpoint triangle. -/
theorem holder_bound_of_scaling {b C β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (hbound : ∀ x ∈ rhoTDomain (centreTriangle 0 b), ∀ y ∈ rhoTDomain (centreTriangle 0 b),
      ∀ s : ℝ, s ∈ Ioo 0 1 → |f (s • x)-f (s • y)| ≤ C*zDist (s • x) (s • y)^β) :
    ∀ x ∈ rhoTDomain (centreTriangle 0 b), ∀ y ∈ rhoTDomain (centreTriangle 0 b),
      |f x-f y| ≤ C*zDist x y^β := by
  intro x hx y hy
  have hright : Continuous (fun s : ℝ => C*zDist (s • x) (s • y)^β) := by
    apply continuous_const.mul
    apply Continuous.rpow_const _ (fun _ => Or.inr hβ)
    unfold zDist
    fun_prop
  have hh := le_at_one_of_scaling (f := fun s => |f (s • x)-f (s • y)|)
    (g := fun s => C*zDist (s • x) (s • y)^β)
    (by simpa only [Pi.sub_apply] using
      ((continuousOn_scalePath hb hf hx).sub (continuousOn_scalePath hb hf hy)).abs)
    hright.continuousOn (fun s hs => hbound x hx y hy s hs)
  simpa only [Pi.sub_apply,one_smul] using hh

/-- Graph node GT-CT-PERS-L#J-closed, limit of weighted quotients
: dilation preserves the non-strict weighted pair
condition. Thus uniform weighted inequalities also reach the endpoint,
including admissible pairs at equality in the distance cutoff. -/
theorem weighted_bound_of_scaling {b C α : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (rhoTDomain (centreTriangle 0 b)))
    (hbound : ∀ x ∈ rhoTDomain (centreTriangle 0 b), ∀ y ∈ rhoTDomain (centreTriangle 0 b),
      0 < zDist x y → zDist x y ≤ x.1/2 → ∀ s ∈ Ioo 0 1,
      (s*x.1)^(1/2:ℝ)*|f (s • x)-f (s • y)| ≤ C*zDist (s • x) (s • y)^α) :
    ∀ x ∈ rhoTDomain (centreTriangle 0 b), ∀ y ∈ rhoTDomain (centreTriangle 0 b),
      0 < zDist x y → zDist x y ≤ x.1/2 →
      x.1^(1/2:ℝ)*|f x-f y| ≤ C*zDist x y^α := by
  intro x hx y hy hz hzρ
  have hw : Continuous (fun s : ℝ => (s*x.1)^(1/2:ℝ)) :=
    (continuous_id.mul continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hright : Continuous (fun s : ℝ => C*zDist (s • x) (s • y)^α) := by
    apply continuous_const.mul
    apply Continuous.rpow_const _ (fun _ => Or.inr hα)
    unfold zDist
    fun_prop
  have hh := le_at_one_of_scaling
    (hw.continuousOn.mul (((continuousOn_scalePath hb hf hx).sub
      (continuousOn_scalePath hb hf hy)).abs)) hright.continuousOn (hbound x hx y hy hz hzρ)
  simpa only [Pi.sub_apply,Pi.mul_apply,one_smul,one_mul] using hh

end CriticalCollapse.CextO2
