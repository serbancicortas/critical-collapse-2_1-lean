module

public import CriticalCollapse.Proofs.BnChainB.Backward

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull

/-- Graph nodes BNCD-CH and BNCD-Z (BNCD-CLOSE §§3.3, 3.5).
On the closed exterior, going from the common coordinate to the
native integral chart gives the same fields as the direct old-label
pullback. The inverse integral Jacobian in the lapse cancels,
including at zero and at the retained right endpoint. -/
theorem bncdZ_exterior_pullback_agreement
    {A Vneg V₀ cut lo hi : ℝ}
    (hA : A < 0) (hn : Vneg < 0) (hcut : 0 < cut) (hcut0 : cut ≤ V₀)
    (hlo : lo < 0) (hhi : 0 < hi)
    {H Hi F Fi K Ki Γ : ℝ → ℝ}
    (hH : IsIncrDiffeoOn 4 H Hi (Icc A V₀) (Icc (H A) (H V₀)))
    (hF : IsIncrDiffeoOn 4 F Fi (Icc Vneg V₀) (Icc lo hi)) (hF0 : F 0 = 0)
    (hK : IsIncrDiffeoOn 4 K Ki (Icc A V₀) (Icc (K A) (K V₀)))
    (hΓ : EqOn Γ K (Icc 0 V₀))
    {Ω r φ : ℝ × ℝ → ℝ} :
    let S := Icc (H A) (H cut)
    let T := Icc (H 0) (H cut)
    let W := Icc (0 : ℝ) hi
    let x := F ∘ Hi
    let χ := Γ ∘ Hi
    let Ωw := paperChartLapse W (K ∘ Fi) Ω
    let rw := paperChartField (K ∘ Fi) r
    let φw := paperChartField (K ∘ Fi) φ
    ∀ y ∈ T, DifferentiableWithinAt ℝ χ S y → ∀ u : ℝ,
      x y ∈ W ∧
      paperChartLapse T x Ωw (u,y) = paperChartLapse S χ Ω (u,y) ∧
      paperChartField x rw (u,y) = paperChartField χ r (u,y) ∧
      paperChartField x φw (u,y) = paperChartField χ φ (u,y) := by
  intro S T W x χ Ωw rw φw y hy hχ u
  have hV₀ := hcut.trans_le hcut0
  have hH0 : (0 : ℝ) ∈ Icc A V₀ := ⟨hA.le,hV₀.le⟩
  have hHC : cut ∈ Icc A V₀ := ⟨hA.le.trans hcut.le,hcut0⟩
  have hT : T ⊆ Icc (H A) (H V₀) :=
    Icc_subset_Icc (hH.mapsTo hH0).1 (hH.mapsTo hHC).2
  have hTS : T ⊆ S := Icc_subset_Icc_left (hH.mapsTo hH0).1
  have hTW : H 0 < H cut := hH.strictMonoOn hH0 hHC hcut
  let z := Hi y
  have hz : z ∈ Icc A V₀ := hH.mapsTo_inv (hT hy)
  have hzH : H z = y := hH.rightInvOn (hT hy)
  have hz0 : 0 ≤ z := (hH.strictMonoOn.le_iff_le hH0 hz).mp (hzH.symm ▸ hy.1)
  let I := Icc (0 : ℝ) V₀
  have hzI : z ∈ I := ⟨hz0,hz.2⟩
  have hzF : z ∈ Icc Vneg V₀ := ⟨hn.le.trans hz0,hz.2⟩
  have hxw : x y ∈ W := by
    refine ⟨?_,(hF.mapsTo hzF).2⟩
    change 0 ≤ F z
    rw [← hF0]
    exact hF.strictMonoOn.monotoneOn ⟨hn.le,hV₀.le⟩ hzF hz0
  have hxAll : x y ∈ Icc lo hi := ⟨hlo.le.trans hxw.1,hxw.2⟩
  have hFi : Fi (x y) = z := hF.leftInvOn hzF
  have hMapsHi : MapsTo Hi T I := by
    intro y' hy'
    have hz' := hH.mapsTo_inv (hT hy')
    have hzH' := hH.rightInvOn (hT hy')
    exact ⟨(hH.strictMonoOn.le_iff_le hH0 hz').mp (hzH'.symm ▸ hy'.1),hz'.2⟩
  have hMapsFi : MapsTo Fi W (Icc A V₀) := by
    intro w hw
    have hw' : w ∈ Icc lo hi := ⟨hlo.le.trans hw.1,hw.2⟩
    have hZ := hF.mapsTo_inv hw'
    have hFw := hF.rightInvOn hw'
    have hNonneg : 0 ≤ Fi w :=
      (hF.strictMonoOn.le_iff_le ⟨hn.le,hV₀.le⟩ hZ).mp (by rw [hF0,hFw]; exact hw.1)
    exact ⟨hA.le.trans hNonneg,hZ.2⟩
  let α := derivWithin Hi (Icc (H A) (H V₀)) y
  let β := derivWithin F (Icc Vneg V₀) z
  let γ := derivWithin K (Icc A V₀) z
  have hHiDer : HasDerivWithinAt Hi α T y :=
    (hH.symm.hasDerivWithinAt (by norm_num) (hT hy)).mono hT
  have hFDer : HasDerivWithinAt F β I z :=
    (hF.hasDerivWithinAt (by norm_num) hzF).mono (Icc_subset_Icc_left hn.le)
  have hKDer := hK.hasDerivWithinAt (by norm_num) hz
  have hΓDer : HasDerivWithinAt Γ γ I z :=
    (hKDer.mono (Icc_subset_Icc_left hA.le)).congr hΓ (hΓ hzI)
  have hUnique := uniqueDiffOn_Icc hTW y hy
  have hDx : derivWithin x T y = β*α := (hFDer.comp y hHiDer hMapsHi).derivWithin hUnique
  have hDχ : derivWithin χ S y = γ*α :=
    (derivWithin_subset hTS hUnique hχ).symm.trans
      ((hΓDer.comp y hHiDer hMapsHi).derivWithin hUnique)
  have hFiDer : HasDerivWithinAt Fi β⁻¹ W (x y) := by
    have h := hF.symm.hasDerivWithinAt (by norm_num) hxAll
    rw [hF.derivWithin_inv_eq (by norm_num) hxAll,hFi] at h
    exact h.mono (Icc_subset_Icc_left hlo.le)
  have hKFiDer : derivWithin (K ∘ Fi) W (x y) = γ*β⁻¹ := by
    have hK' : HasDerivWithinAt K γ (Icc A V₀) (Fi (x y)) := hFi.symm ▸ hKDer
    exact (hK'.comp _ hFiDer hMapsFi).derivWithin (uniqueDiffOn_Icc hhi _ hxw)
  have hβ : β ≠ 0 := (hF.derivWithin_pos (by norm_num) hzF).ne'
  have hEq : Γ (Hi y) = K z := hΓ hzI
  refine ⟨hxw,?_⟩
  simp only [paperChartLapse,paperChartField,Ωw,rw,φw,Function.comp_apply,χ,hFi,hEq,hDx,hDχ,hKFiDer]
  refine ⟨?_,trivial,trivial⟩
  calc
    Ω (u,K z)*(γ*β⁻¹)*(β*α) = Ω (u,K z)*(γ*α)*(β⁻¹*β) := by ring
    _ = Ω (u,K z)*(γ*α) := by rw [inv_mul_cancel₀ hβ,mul_one]

end CriticalCollapse.BnChainB
