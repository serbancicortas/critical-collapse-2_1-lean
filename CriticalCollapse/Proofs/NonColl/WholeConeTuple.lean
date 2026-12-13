module

public import CriticalCollapse.Proofs.NonColl.WholeConeChart
public import CriticalCollapse.Proofs.NonColl.WholeConeSourceRay

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.NonColl
open Set B0 DoubleNull Eps290
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1 and L.2383): form the entire characteristic tuple in a
smooth common chart and recover the prescribed data in both of the
paper's coordinates. Its Ray constraint and regularity hold even at
the common-chart point corresponding to V=0. -/
theorem nonCollapsingDataDefinition_wholeConeTuple
    {n : ℕ} (hn : 1 ≤ n) {t VC V₀ ε : ℝ} (ht : t < 0)
    (hLC : b0VGamma n t < VC) (hC : VC < 0) (hV₀ : 0 < V₀)
    {r φ : ℝ × ℝ → ℝ} {O G : ℝ → ℝ}
    (cr : ContDiffOn ℝ 4 (fun V => r (t,V)) (Icc (b0VGamma n t) V₀))
    (cφ : ContDiffOn ℝ 3 (fun V => φ (t,V)) (Icc (b0VGamma n t) V₀))
    (cG : ContDiffOn ℝ 3 G (Icc (b0VGamma n t) V₀))
    (pG : ∀ V ∈ Icc (b0VGamma n t) V₀, 0 < G V)
    (r0 : r (t,b0VGamma n t) = 0) (O0 : O t = 1)
    (gI : ∀ V ∈ Ico (b0VGamma n t) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (dr : ∀ V ∈ Icc (b0VGamma n t) V₀,
      0 < derivWithin (fun s => r (t,s)) (Icc (b0VGamma n t) V₀) V)
    (dG : ∀ V ∈ Icc (b0VGamma n t) V₀, HasDerivWithinAt (fun s => Real.log (G s))
      (raychaudhuriCoefficient (Icc (b0VGamma n t) V₀) ε
        (fun s => r (t,s)) (fun s => φ (t,s)) V) (Icc (b0VGamma n t) V₀) V) :
    ∃ K J : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
      let b := K VC
      let X := K V₀
      t < b ∧ b < 0 ∧ b < X ∧
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) VC) ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
        (Icc (b0VGamma n t) V₀) (Icc t X) ∧
      ContDiffOn ℝ 3 XL (Icc t X) ∧
      ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X) ∧
      (∀ v ∈ Icc t X, GtCore148.edgeRay (Icc t X) XL v = 0) ∧
      (∀ v ∈ Ioc t X, 0 < (XL v).1) ∧
      (∀ v ∈ Icc t b, (XL v).1 = r (t,b0Vchart n v) ∧
        Real.exp (XL v).2.1 = O v ∧ (XL v).2.2 = (1-ε)*φ (t,b0Vchart n v)) ∧
      (XL t).2.1 = 0 ∧
      ∀ V ∈ Icc (b0VGamma n t) V₀,
        (XL (K V)).1 = r (t,V) ∧ Real.exp (XL (K V)).2.1 * J V = G V ∧
        (XL (K V)).2.2 = (1-ε)*φ (t,V) := by
  let L := b0VGamma n t
  let I := Icc L V₀
  have hL : L < 0 := hLC.trans hC
  obtain ⟨K,J,_,dK,pJ,eK,eJ,hD⟩ :=
    nonCollapsingDataDefinition_wholeConeChart hn hLC hC hV₀
  have hbase : GammaCe.inverseOutgoingChart n L = t := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have h := b0Vchart_b0vOfV hn hL
    exact le_antisymm
      ((b0Vchart_le_iff hn (b0vOfV_neg hL) ht).mp h.le)
      ((b0Vchart_le_iff hn ht (b0vOfV_neg hL)).mp h.symm.le)
  rw [hbase] at hD
  let X := K V₀
  let b := K VC
  let T := Icc t X
  let k := Function.invFunOn K I
  have hLI : L ∈ I := ⟨le_rfl,(hL.trans hV₀).le⟩
  have hCI : VC ∈ I := ⟨hLC.le,(hC.trans hV₀).le⟩
  have hVI : V₀ ∈ I := ⟨hLI.2,le_rfl⟩
  have hKt : K L = t := (eK ⟨le_rfl,hLC.le⟩).trans hbase
  have htb : t < b := hKt ▸ hD.strictMonoOn hLI hCI hLC
  have hb : b < 0 := by
    change K VC < 0
    rw [eK ⟨hLC.le,le_rfl⟩,GammaCe.inverseOutgoingChart_eq_b0vOfV]
    exact b0vOfV_neg hC
  have hbX : b < X := hD.strictMonoOn hCI hVI (hC.trans hV₀)
  let rX := (fun V => r (t,V)) ∘ k
  let φX := (fun V => φ (t,V)) ∘ k
  let Gₓ := fun v => derivWithin k T v * G (k v)
  let XL := fun v => (rX v,Real.log (Gₓ v),(1-ε)*φX v)
  have cRX : ContDiffOn ℝ 4 rX T := cr.comp hD.contDiffOn_inv hD.mapsTo_inv
  have cPX : ContDiffOn ℝ 3 φX T :=
    cφ.comp (hD.contDiffOn_inv.of_le (by norm_num)) hD.mapsTo_inv
  have pGₓ (v : ℝ) (hv : v ∈ T) : 0 < Gₓ v :=
    mul_pos (hD.symm.derivWithin_pos (by norm_num) hv) (pG (k v) (hD.mapsTo_inv hv))
  have cGX : ContDiffOn ℝ 3 Gₓ T :=
    hD.symm.contDiffOn_derivWithin.mul ((cG.comp
      (hD.contDiffOn_inv.of_le (by norm_num)) hD.mapsTo_inv).congr (fun _ _ => rfl))
  have cXL : ContDiffOn ℝ 3 XL T :=
    (cRX.of_le (by norm_num)).prodMk
      ((cGX.log (fun v hv => (pGₓ v hv).ne')).prodMk (contDiffOn_const.mul cPX))
  have dRX (v : ℝ) (hv : v ∈ T) : 0 < derivWithin rX T v := by
    rw [(((cr.differentiableOn (by norm_num) _ (hD.mapsTo_inv hv)).hasDerivWithinAt).comp v
      (hD.symm.hasDerivWithinAt (by norm_num) hv) hD.mapsTo_inv).derivWithin
        (hD.uniqueDiffOn' v hv)]
    exact mul_pos (dr _ (hD.mapsTo_inv hv)) (hD.symm.derivWithin_pos (by norm_num) hv)
  have dGX := nonCollapsingDataDefinition_pullbackConeRay hD.uniqueDiffOn' hD.uniqueDiffOn
    (cr.of_le (by norm_num)) (cφ.of_le (by norm_num))
    (hD.contDiffOn_inv.of_le (by norm_num)) hD.mapsTo_inv dr
    (fun v hv => hD.symm.derivWithin_pos (by norm_num) hv) pG dG
  have rMono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc cr.continuousOn dr
  have hpR (v : ℝ) (hv : v ∈ Ioc t X) : 0 < rX v := by
    have hVT : v ∈ T := ⟨hv.1.le,hv.2⟩
    have hk : k t < k v := hD.symm.strictMonoOn (hKt ▸ hD.mapsTo hLI) hVT hv.1
    have hk0 : k t = L := by rw [← hKt]; exact hD.leftInvOn hLI
    rw [hk0] at hk
    have hh : r (t,b0VGamma n t) < r (t,k v) := rMono hLI (hD.mapsTo_inv hVT) hk
    rwa [r0] at hh
  have dInv (V : ℝ) (hV : V ∈ I) : derivWithin k T (K V) * J V = 1 := by
    have hh := hD.derivWithin_inv_mul (by norm_num) hV
    rw [(dK V).hasDerivWithinAt.derivWithin (hD.uniqueDiffOn V hV)] at hh
    exact hh
  have whole (V : ℝ) (hV : V ∈ I) :
      (XL (K V)).1 = r (t,V) ∧ Real.exp (XL (K V)).2.1 * J V = G V ∧
        (XL (K V)).2.2 = (1-ε)*φ (t,V) := by
    have hinv : k (K V) = V := hD.leftInvOn hV
    change r (t,k (K V)) = _ ∧ Real.exp (Real.log (Gₓ (K V))) * J V = _ ∧
      (1-ε)*φ (t,k (K V)) = _
    rw [Real.exp_log (pGₓ _ (hD.mapsTo hV))]
    dsimp only [Gₓ]
    rw [hinv,mul_right_comm,dInv V hV,one_mul]
    exact ⟨rfl,rfl,rfl⟩
  have near (v : ℝ) (hv : v ∈ Icc t b) :
      (XL v).1 = r (t,b0Vchart n v) ∧ Real.exp (XL v).2.1 = O v ∧
        (XL v).2.2 = (1-ε)*φ (t,b0Vchart n v) := by
    have hVT : v ∈ T := ⟨hv.1,hv.2.trans hbX.le⟩
    have hV : k v ∈ I := hD.mapsTo_inv hVT
    have he : K (k v) = v := hD.rightInvOn hVT
    have hle : k v ≤ VC := by
      by_contra! hlt
      have hh := hD.strictMonoOn hCI hV hlt
      linarith only [hv.2,he,hh]
    have hs : k v ∈ Icc L VC := ⟨hV.1,hle⟩
    have hneg : k v < 0 := hle.trans_lt hC
    have hc : GammaCe.inverseOutgoingChart n (k v) = v := (eK hs).symm.trans he
    have hpaper : b0Vchart n v = k v := by
      calc
        b0Vchart n v = b0Vchart n (GammaCe.inverseOutgoingChart n (k v)) :=
          congrArg (b0Vchart n) hc.symm
        _ = k v := by rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hneg]
    have hw := whole (k v) hV
    rw [he] at hw
    refine ⟨hpaper ▸ hw.1,?_,hpaper ▸ hw.2.2⟩
    apply (mul_right_cancel₀ (pJ (k v)).ne')
    rw [hw.2.1,gI (k v) ⟨hV.1,hneg⟩,eJ hs,
      GammaCe.outgoingJacobian_sourceFormula n hneg,hc,mul_comm]
  refine ⟨K,J,XL,htb,hb,hbX,fun V => ⟨dK V,pJ V⟩,eK,hD,cXL,cRX,?_,hpR,near,?_,whole⟩
  · exact nonCollapsingDataDefinition_edgeRay_of_logDerivative hD.uniqueDiffOn'
      (fun v hv => (dRX v hv).ne') dGX
  · have ht' : t ∈ T := ⟨le_rfl,htb.le.trans hbX.le⟩
    have he := (near t ⟨le_rfl,htb.le⟩).2.1
    change Real.log (Gₓ t) = 0
    simpa only [XL,Real.exp_log (pGₓ t ht'),O0,Real.log_one] using congrArg Real.log he

end CriticalCollapse.NonColl
