module

public import CriticalCollapse.Proofs.Near256.SegmentData
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO2 CtxGs187 Ctx202 BdBondi ZClass Loc4 Loc4b DoubleNull YClass
open scoped ENNReal

/-- Graph node CTX-PERS, initial-cone base:
classical C² data bound the weighted first-derivative cone seminorm at
width at most one, including its vertex. -/
theorem coneWeightedSize_one_le_second {α ℓ B : ℝ} {f : ℝ → ℝ}
    (hα : α ≤ 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ℓ))
    (hb : ∀ t ∈ Icc 0 ℓ, |iteratedDerivWithin 2 f (Icc 0 ℓ) t| ≤ B) :
    coneWeightedSize 1 α ℓ f ≤ ENNReal.ofReal B := by
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hxy.1 _)).mpr
  have hlip := abs_sub_iter_le hf hℓ (j := 1) (by norm_num) hb ⟨hx.1.le,hx.2⟩ hy
  have hxpow : x^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hx.1.le (hx.2.trans hℓ1) (by norm_num)
  have hs1 : |x-y| ≤ 1 := by linarith only [hxy.2,hx.2,hℓ1]
  have hpow : |x-y| ≤ |x-y|^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxy.1 hs1 hα
  calc x^(1/2:ℝ)*|iteratedDerivWithin 1 f (Icc 0 ℓ) x-iteratedDerivWithin 1 f (Icc 0 ℓ) y|
      ≤ 1*(B*|x-y|) := mul_le_mul hxpow hlip (abs_nonneg _) zero_le_one
    _ ≤ B*|x-y|^α := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hpow hB

/-- Graph node CTX-PERS, actual initial
scalar second jets: model normalization f(v)=d(v/2) gives the cap M/4. -/
theorem ctxNear_initial_second_bound {Λ R α M ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ 2*R) :
    ∀ v ∈ Icc 0 ℓ, |iteratedDerivWithin 2 (modelConeData φ 0) (Icc 0 ℓ) v| ≤ M/4 := by
  let J := Icc (0:ℝ) (2*R)
  have hmap : MapsTo (fun v : ℝ => v/2) J (Icc 0 R) :=
    fun v hv => ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have he : EqOn (modelConeData φ 0) (fun v => d (v/2)) J := by
    intro v hv
    simpa only [modelConeData,zero_add] using (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv⟩).2
  have hreg : ContDiffOn ℝ 2 (modelConeData φ 0) J := (hd.1.comp (by fun_prop) hmap).congr he
  have hIJ : Icc (0:ℝ) ℓ ⊆ J := fun _ hv => ⟨hv.1,hv.2.trans hℓR⟩
  have hC : ckNorm 2 R d ≤ M := by
    have hn := ySemi_nonneg (α := α) (ℓ := R) (f := d)
    dsimp [yNorm] at hNorm
    linarith only [hNorm,hn]
  intro v hv
  rw [iteratedWithin_subset hIJ (uniqueDiffOn_Icc hℓ) (uniqueDiffOn_Icc (by linarith [hdev.1])) 2 hreg hv,
    iteratedDerivWithin_congr he (hIJ hv),secondWithin_scale_half hdev.1 hd.1 (hIJ hv),abs_mul]
  have hb := (abs_le_ckNorm hd.1 le_rfl (hmap (hIJ hv))).trans hC
  norm_num
  linarith only [hb]

/-- Graph node CTX-PERS: the source initial
cone supplies a uniform Y¹ bound and a vanishing radius second seminorm. -/
theorem ctxNear_initial_one_bound {Λ R a α K M ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hM : 0 ≤ M) (haR : a ≤ 2*R) (hα : α ≤ 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓa : ℓ ≤ a)
    (hsub : centreTriangle 0 ℓ ⊆ lowerRegion a D) :
    coneYOneSize α ℓ (modelConeData φ 0) ≤ ENNReal.ofReal (2*M+a*K+K) ∧
    holderSemi1 (α-1/2) (Icc 0 ℓ)
      (iteratedDerivWithin 2 (fun v => r (0,v)) (Icc 0 ℓ)) = 0 := by
  have hsub' : centreTriangle 0 (0+ℓ) ⊆ lowerRegion a D := by simpa only [zero_add] using hsub
  obtain ⟨hv,hf⟩ := ctxNear_modelCone_low_jets hdev hb hd hNorm hℓ hsub'
  have hℓR := hℓa.trans haR
  have hmap : MapsTo (fun x : ℝ => ((0,x) : ℝ × ℝ)) (Icc 0 ℓ) D :=
    fun x hx => (hsub ⟨le_rfl,hx.1,hx.2⟩).2.2.2
  have hreg : ContDiffOn ℝ 2 (modelConeData φ 0) (Icc 0 ℓ) := by
    unfold modelConeData
    simp only [zero_add]
    exact hdev.2.2.2.2.2.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hw := coneWeightedSize_one_le_second hα hℓ hℓ1 hM hreg
    (fun v hv => (ctxNear_initial_second_bound hdev hd hNorm hℓ hℓR v hv).trans (by linarith only [hM]))
  have hK : 0 ≤ K := (hdev.2.2.2.2.2.1.2.2.2.2.2.1 (0,0) (hmap ⟨le_rfl,hℓ.le⟩)).le.trans
    (hb.lapseUpper _ (hsub ⟨le_rfl,le_rfl,hℓ.le⟩))
  have ha : 0 ≤ a := hℓ.le.trans hℓa
  constructor
  · rw [iteratedDerivWithin_one] at hf
    calc coneYOneSize α ℓ (modelConeData φ 0) ≤ _ := add_le_add (add_le_add hv hf) hw
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) hK,← ENNReal.ofReal_add (by positivity) hM]
        congr 1; ring
  · have he : EqOn (fun v => r (0,v)) (fun v => (1/2:ℝ)*id v) (Icc 0 ℓ) := by
      intro v hv
      have hh := (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv.1,hv.2.trans hℓR⟩).1
      simpa only [id_eq,div_eq_mul_inv,mul_comm,one_mul] using hh
    have hz : ∀ v ∈ Icc 0 ℓ, iteratedDerivWithin 2 (fun v => r (0,v)) (Icc 0 ℓ) v = 0 := by
      intro v hv
      rw [iteratedDerivWithin_congr he hv,iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_id (h := uniqueDiffOn_Icc hℓ) (hx := hv)]
      norm_num
    apply le_antisymm ?_ bot_le
    apply iSup₂_le
    intro x hx
    apply iSup₂_le
    intro y hy
    apply iSup_le
    intro _
    rw [hz x hx,hz y hy]
    simp

end CriticalCollapse.Near256
