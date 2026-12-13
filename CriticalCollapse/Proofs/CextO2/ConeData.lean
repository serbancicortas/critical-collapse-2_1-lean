module

public import CriticalCollapse.Proofs.CextO2.InitialHolder
public import CriticalCollapse.Proofs.CextO.ForwardGauge

@[expose] public section

namespace CriticalCollapse.CextO2

open Set ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, edge norm bookkeeping:
a real pairwise Holder bound controls the exact within-edge seminorm. -/
theorem holderSemi1_le_of_pair_bound {I : Set ℝ} {f : ℝ → ℝ} {β C : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → |f x-f y| ≤ C*|x-y|^β) :
    holderSemi1 β I f ≤ ENNReal.ofReal C := by
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) β)]
  exact h x hx y hy hxy

/-- Graph node CTX-STRIP, interval restriction:
iterated within-interval derivatives restrict at exactly their classical order. -/
theorem iteratedWithin_subset {I J : Set ℝ} (hIJ : I ⊆ J)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) (j : ℕ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ j f J) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin j f I x = iteratedDerivWithin j f J x := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset hIJ hI hJ hf hx]

/-- Graph node CTX-STRIP, model cone normalization
: f(v)=d(v/2) has f''(v)=d''(v/2)/4,
with derivatives within both closed source intervals. -/
theorem secondWithin_scale_half {R : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 2 d (Icc 0 R)) {v : ℝ} (hv : v ∈ Icc 0 (2*R)) :
    iteratedDerivWithin 2 (fun v => d (v/2)) (Icc 0 (2*R)) v =
      (1/4:ℝ)*iteratedDerivWithin 2 d (Icc 0 R) (v/2) := by
  have hU := uniqueDiffOn_Icc (by linarith : (0:ℝ) < 2*R)
  have hmap : MapsTo (fun v : ℝ => v/2) (Icc 0 (2*R)) (Icc 0 R) :=
    fun _ hv => ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hlin : HasDerivWithinAt (fun v : ℝ => v/2) (1/2) (Icc 0 (2*R)) v :=
    (hasDerivWithinAt_id v (Icc 0 (2*R))).div_const 2
  have hlin2 : iteratedDerivWithin 2 (fun v : ℝ => v/2) (Icc 0 (2*R)) v = 0 := by
    have heq : (fun v : ℝ => v/2) = (fun v : ℝ => (1/2)*id v) := by funext v; simp only [id_eq]; ring
    rw [heq,iteratedDerivWithin_const_mul_field,iteratedDerivWithin_id (h := hU) (hx := hv)]
    norm_num
  have hc : ContDiffWithinAt ℝ 2 (fun v : ℝ => v/2) (Icc 0 (2*R)) v := by fun_prop
  have he := iteratedDerivWithin_comp_two (f := fun v : ℝ => v/2) (g := d) (x := v) (hd (v/2) (hmap hv)) hc
    (uniqueDiffOn_Icc hR) hU hv hmap
  have hlin' : derivWithin (fun v : ℝ => v/2) (Icc 0 (2*R)) v = (1/2:ℝ) := hlin.derivWithin (hU v hv)
  rw [hlin',hlin2] at he
  simpa only [Function.comp_def,mul_zero,zero_mul,add_zero,
    show (1/2:ℝ)^2=1/4 by norm_num,mul_comm] using he

/-- Graph node CTX-STRIP, actual initial scalar edge
: on every closed subinterval v>=delta>0 of C,
the source Y-norm controls both the second tangential derivative supremum
and its alpha Holder seminorm, with constants independent of the subinterval.
No global ContDiff or unproved edge regularity is assumed. -/
theorem ctxStrip_coneScalarEdge {Λ R α M δ v₀ v₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδv : δ ≤ v₀) (hv : v₀ < v₁) (hvR : v₁ ≤ 2*R) :
    supNorm1 (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (0,v)) (Icc v₀ v₁)) ≤
        ENNReal.ofReal (M/4) ∧
    holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (0,v)) (Icc v₀ v₁)) ≤
      ENNReal.ofReal ((((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*M)/4*(1/2:ℝ)^α) := by
  let I := Icc v₀ v₁
  let J := Icc (0:ℝ) (2*R)
  let f := fun v => d (v/2)
  have hIJ : I ⊆ J := fun _ hx => ⟨by linarith [hx.1],hx.2.trans hvR⟩
  have hmap : MapsTo (fun v : ℝ => v/2) J (Icc 0 R) :=
    fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hfc : ContDiffOn ℝ 2 f J := hd.1.comp (by fun_prop) hmap
  have he : EqOn (fun v => φ (0,v)) f J := fun v hv =>
    (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv⟩).2
  have htrace : ContDiffOn ℝ 2 (fun v => φ (0,v)) J := hfc.congr he
  have hder (x : ℝ) (hx : x ∈ I) :
      iteratedDerivWithin 2 (fun v => φ (0,v)) I x =
        (1/4:ℝ)*iteratedDerivWithin 2 d (Icc 0 R) (x/2) := by
    rw [iteratedWithin_subset hIJ (uniqueDiffOn_Icc hv) (uniqueDiffOn_Icc (by linarith [hdev.1])) 2 htrace hx,
      iteratedDerivWithin_congr he (hIJ hx)]
    exact secondWithin_scale_half hdev.1 hd.1 (hIJ hx)
  have hC2 : YClass.ckNorm 2 R d ≤ M := by
    have hy := YClass.ySemi_nonneg (α := α) (ℓ := R) (f := d)
    dsimp [YClass.yNorm] at hNorm
    linarith
  have hsup : ∀ x ∈ I, |iteratedDerivWithin 2 (fun v => φ (0,v)) I x| ≤ M/4 := by
    intro x hx
    rw [hder x hx,abs_mul,show |(1/4:ℝ)|=1/4 by norm_num]
    have hh := (YClass.abs_le_ckNorm (j := 2) hd.1 (by norm_num) (hmap (hIJ hx))).trans hC2
    nlinarith
  constructor
  · apply iSup₂_le
    intro x hx
    exact ENNReal.ofReal_le_ofReal (hsup x hx)
  · apply holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [hder x hx,hder y hy,← mul_sub,abs_mul,show |(1/4:ℝ)|=1/4 by norm_num]
    have hh := ctxStrip_initialData_second_holder (by linarith : 0 < δ/2) hα0 hα1 hM hd hNorm
      (x/2) ⟨by linarith [hx.1],(hmap (hIJ hx)).2⟩
      (y/2) ⟨by linarith [hy.1],(hmap (hIJ hy)).2⟩
    calc (1/4:ℝ)*|iteratedDerivWithin 2 d (Icc 0 R) (x/2)-iteratedDerivWithin 2 d (Icc 0 R) (y/2)|
        ≤ (1/4:ℝ)*((((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*M)*|x/2-y/2|^α) :=
          mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by
        rw [show x/2-y/2=(1/2:ℝ)*(x-y) by ring,abs_mul,
          show |(1/2:ℝ)|=1/2 by norm_num,Real.mul_rpow (by norm_num) (abs_nonneg _)]
        ring

/-- Graph node CTX-STRIP, actual initial radius edge
: the model radius trace is linear, so its third
within-edge derivative and both top edge quantities vanish exactly. -/
theorem ctxStrip_coneRadiusEdge {Λ R v₀ v₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hv₀ : 0 ≤ v₀) (hv : v₀ < v₁) (hvR : v₁ ≤ 2*R) (β : ℝ) :
    (∀ v ∈ Icc v₀ v₁, iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v₀ v₁) v = 0) ∧
    supNorm1 (Icc v₀ v₁) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v₀ v₁)) = 0 ∧
    holderSemi1 β (Icc v₀ v₁) (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v₀ v₁)) = 0 := by
  have he : EqOn (fun v => r (0,v)) (fun v => v/2) (Icc v₀ v₁) := by
    intro v hv'
    exact (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv₀.trans hv'.1,hv'.2.trans hvR⟩).1
  have hder : ∀ v ∈ Icc v₀ v₁, iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v₀ v₁) v = 0 := by
    intro v hv'
    rw [iteratedDerivWithin_congr he hv']
    have heq : (fun v : ℝ => v/2) = (fun v : ℝ => (1/2)*id v) := by funext v; simp only [id_eq]; ring
    rw [heq,iteratedDerivWithin_const_mul_field,iteratedDerivWithin_id (h := uniqueDiffOn_Icc hv) (hx := hv')]
    norm_num
  refine ⟨hder,le_antisymm ?_ bot_le,le_antisymm ?_ bot_le⟩
  · apply iSup₂_le
    intro v hv'
    rw [hder v hv']
    simp
  · have hh : holderSemi1 β (Icc v₀ v₁)
        (iteratedDerivWithin 3 (fun v => r (0,v)) (Icc v₀ v₁)) ≤ ENNReal.ofReal 0 := by
      apply holderSemi1_le_of_pair_bound
      intro x hx y hy _
      rw [hder x hx,hder y hy]
      simp
    simpa only [ENNReal.ofReal_zero] using hh

end CriticalCollapse.CextO2
