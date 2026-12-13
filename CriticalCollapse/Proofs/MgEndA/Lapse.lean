module

public import CriticalCollapse.Proofs.MgEndA.RadiusBase
public import CriticalCollapse.Proofs.MgEndA.RayModel

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


/-- Graph node MG-APP-DATA#gauge-lapse (arXiv v1 L.2371-2385), actual source prescriptions in BOTH charts: derive the
model lapse identification, overlap covariance, normalization and exterior
C3 regularity. The full SOL and EXTPOS inputs and the source ODE initial
values are retained; no prescribed lapse formula is assumed. -/
theorem mgAppData_lapseSource_of_inputs (hε : 0 < ε)
    (hu : uEps ε ∈ Ico uIn 0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1/(b0c n^2+1))))
    (Lp Le : ℝ → ℝ)
    (hLp : ∀ v ∈ Ico (uEps ε) 0, 0 < Lp v)
    (hLe : ∀ V ∈ Icc (b0VC n Λ (uEps ε)) V0, 0 < Le V)
    (hLp0 : Lp (uEps ε) = 1)
    (hMatch : Le (b0VC n Λ (uEps ε)) =
      2*(n:ℝ)*|b0VC n Λ (uEps ε)|^(2*(n:ℝ)-1) * Lp (b0vC n Λ (uEps ε)))
    (hRayp :
      let I := Ico (uEps ε) 0
      let f := fun v => r (toUV n (uEps ε,v))
      let p := fun v => φ (toUV n (uEps ε,v))
      ∀ v ∈ I, HasDerivWithinAt (fun y => Real.log (Lp y))
        ((derivWithin (derivWithin f I) I v + f v * ((1-ε)*derivWithin p I v)^2) /
          derivWithin f I v) I v)
    (hRaye :
      let I := Icc (b0VC n Λ (uEps ε)) V0
      let f := fun V => r (uEps ε,V)
      let p := fun V => φ (uEps ε,V)
      ∀ V ∈ I, HasDerivWithinAt (fun y => Real.log (Le y))
        ((derivWithin (derivWithin f I) I V + f V * ((1-ε)*derivWithin p I V)^2) /
          derivWithin f I V) I V) :
    (∀ v ∈ Ico (uEps ε) 0,
      Lp v = 2 * derivWithin (fun w => r (toUV n (uEps ε,w))) (Ico (uEps ε) 0) v *
        Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε)
          (r (toUV n (uEps ε,v)))) ∧
    (∀ V ∈ Icc (b0VC n Λ (uEps ε)) V0,
      Le V = 2 * partialV (b0P n uIn V0) r (uEps ε,V) *
        Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (r (uEps ε,V))) ∧
    Lp (uEps ε) = 1 ∧
    Elem.dataOmega2 (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) 0 = 1 ∧
    ContDiffOn ℝ 3 Le (Icc (b0VC n Λ (uEps ε)) V0) ∧
    ContDiffOn ℝ 3 (fun V => Real.sqrt (Le V)) (Icc (b0VC n Λ (uEps ε)) V0) ∧
    (∀ V ∈ Ico (b0VC n Λ (uEps ε)) 0,
      Le V = 2*(n:ℝ)*|V|^(2*(n:ℝ)-1) * Lp (b0vOfV n V)) := by
  let a := uEps ε
  let vC := b0vC n Λ a
  let VC := b0VC n Λ a
  let Ip := Ico a 0
  let Ie := Icc VC V0
  let R := forwardRadius r V0 ε
  let d := forwardDatum n r φ V0 ε
  let fp := fun v => r (toUV n (a,v))
  let pp := fun v => φ (toUV n (a,v))
  let fe := fun V => r (a,V)
  let pe := fun V => φ (a,V)
  have hrad := mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hR : 0 < R := hrad.2.2.2.2.1
  have hd : ContDiffOn ℝ 3 d (Icc 0 R) := hrad.2.2.2.2.2.2.2.2
  have hfp : ContDiffOn ℝ 4 fp Ip := (hB0Sol.2.1 4).2.1.comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu.1,hv.1,hv.2⟩)
  have hpp : ContDiffOn ℝ 3 pp Ip := (hB0Sol.2.1 3).2.2.comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu.1,hv.1,hv.2⟩)
  have hpaper := paperChart_solutionAndPartialV hn huIn hV0 hB0Sol.1
  have hdp : ∀ v ∈ Ip, derivWithin fp Ip v =
      partialV (b0D uIn) (fun q => r (toUV n q)) (a,v) := by
    intro v hv
    exact (B0.hasDerivWithinAt_vslice
      ((hB0Sol.2.1 1).2.1.differentiableOn one_ne_zero _ ⟨hu.1,hv.1,hv.2⟩)
      (fun v hv => ⟨hu.1,hv.1,hv.2⟩)).derivWithin (uniqueDiffOn_Ico a 0 v hv)
  have hdppos : ∀ v ∈ Ip, 0 < derivWithin fp Ip v := by
    intro v hv
    rw [hdp v hv]
    exact (show (0:ℝ)<1/2 by norm_num).trans_le
      (b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0Sol _ ⟨hu.1,hv.1,hv.2⟩).2.1
  have hpmapV : MapsTo (b0Vchart n) Ip (forwardConeInterval n V0 ε) := by
    intro v hv
    exact ⟨(b0Vchart_le_iff (n := n) (by omega) hu.2 hv.2).2 hv.1,
      (b0Vchart_neg hv.2).le.trans hV0.le⟩
  have hpmap : MapsTo fp Ip (Icc 0 R) := by
    intro v hv
    rw [← hrad.2.2.2.2.2.1]
    exact ⟨b0Vchart n v,hpmapV hv,rfl⟩
  have hptrace : ∀ v ∈ Ip, d (fp v) = (1-ε)*pp v := by
    intro v hv
    exact forwardDatum_on_cone hrad.1.injOn (hpmapV hv)
  have hFp := mgAppData_rayModel (uniqueDiffOn_Ico a 0) hR hfp hpp hd hpmap hdppos hptrace
  have hdp0 : derivWithin fp Ip a = 1/2 := by
    rw [hdp a ⟨le_rfl,hu.2⟩,hpaper.2 (a,a) ⟨hu.1,le_rfl,hu.2⟩]
    exact (hB0Sol.2.2 a hu).2.2.2
  have hfa : fp a = 0 := (hB0Sol.2.2 a hu).1
  have hLpmodel : ∀ v ∈ Ip,
      Lp v = 2 * derivWithin fp Ip v * Elem.dataOmega2 R d (fp v) := by
    apply mgAppData_rayUnique_halfOpen hLp hFp.2.1 hRayp hFp.2.2
    rw [hLp0,hdp0,hfa]
    simp [Elem.dataOmega2]
  have hP1a : |a| < b0K n Λ ^ (-(1/(b0c n^2+1))) := by
    apply lt_of_le_of_lt _ hP1
    rw [abs_of_neg hu.2,abs_of_neg huIn]
    linarith only [hu.1]
  have hva : a < vC := (b0Par_P1 n hn hΛ hu.2).2 hP1a a ⟨le_rfl,hu.2⟩
  have hvc0 : vC < 0 := b0vC_neg n hΛ hu.2
  have hVC0 : VC < 0 := b0Vchart_neg hvc0
  have hsub : Ie ⊆ forwardConeInterval n V0 ε := by
    intro V hV
    exact ⟨((b0Vchart_le_iff (n := n) (by omega) hu.2 hvc0).2 hva.le).trans hV.1,hV.2⟩
  have hmapE : MapsTo (fun V : ℝ => (a,V)) Ie (b0P n uIn V0) :=
    fun V hV => ⟨hu.1,hu.2,(hsub hV).1,(hsub hV).2⟩
  have hfe : ContDiffOn ℝ 4 fe Ie := hrad.2.1.mono hsub
  have hpe : ContDiffOn ℝ 3 pe Ie := hB0Sol.1.2.2.2.2.1.comp
    (contDiffOn_const.prodMk contDiffOn_id) hmapE
  have hde : ∀ V ∈ Ie, derivWithin fe Ie V = partialV (b0P n uIn V0) r (a,V) := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) _ (hmapE hV)) hmapE).derivWithin
        (uniqueDiffOn_Icc (hVC0.trans hV0) V hV)
  have hdepos : ∀ V ∈ Ie, 0 < derivWithin fe Ie V := by
    intro V hV
    rw [hde V hV]
    exact mgApp_radiusPositive_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos _ (hmapE hV)
  have hemap : MapsTo fe Ie (Icc 0 R) := by
    intro V hV
    rw [← hrad.2.2.2.2.2.1]
    exact ⟨V,hsub hV,rfl⟩
  have hetrace : ∀ V ∈ Ie, d (fe V) = (1-ε)*pe V :=
    fun V hV => forwardDatum_on_cone hrad.1.injOn (hsub hV)
  have hFe := mgAppData_rayModel (uniqueDiffOn_Icc (hVC0.trans hV0)) hR hfe hpe hd hemap hdepos hetrace
  have hJac : ∀ v ∈ Ip, b0Vchart n v ∈ Ie →
      derivWithin fe Ie (b0Vchart n v) =
        (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) * derivWithin fp Ip v := by
    intro v hv hV
    rw [hde _ hV,hdp v hv,hpaper.2 (a,v) ⟨hu.1,hv.1,hv.2⟩]
    change partialV (b0P n uIn V0) r (a,b0Vchart n v) =
      (2*(n:ℝ)*|b0VGamma n v|^(2*(n:ℝ)-1)) *
        (partialV (b0P n uIn V0) r (a,b0Vchart n v) /
          (2*(n:ℝ)*|b0VGamma n v|^(2*(n:ℝ)-1)))
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (centreChartJacobian hn hv.2).1.ne']
  have hebase : Le VC = 2 * derivWithin fe Ie VC * Elem.dataOmega2 R d (fe VC) := by
    rw [hMatch,hLpmodel vC ⟨hva.le,hvc0⟩]
    have hj := hJac vC ⟨hva.le,hvc0⟩ ⟨le_rfl,(hVC0.trans hV0).le⟩
    change derivWithin fe Ie VC = (2*(n:ℝ)*|VC|^(2*(n:ℝ)-1)) * derivWithin fp Ip vC at hj
    rw [hj]
    change (2*(n:ℝ)*|VC|^(2*(n:ℝ)-1)) *
      (2 * derivWithin fp Ip vC * Elem.dataOmega2 R d (fp vC)) =
        2 * ((2*(n:ℝ)*|VC|^(2*(n:ℝ)-1)) * derivWithin fp Ip vC) * Elem.dataOmega2 R d (fp vC)
    ring
  have hLemodel : ∀ V ∈ Ie,
      Le V = 2 * derivWithin fe Ie V * Elem.dataOmega2 R d (fe V) :=
    mgAppData_rayUnique hLe hFe.2.1 hRaye hFe.2.2 hebase
  have hLec : ContDiffOn ℝ 3 Le Ie := hFe.1.congr hLemodel
  refine ⟨hLpmodel,?_,hLp0,by simp [Elem.dataOmega2],hLec,hLec.sqrt (fun V hV => (hLe V hV).ne'),?_⟩
  · intro V hV
    rw [hLemodel V hV,hde V hV]
  · intro V hV
    have hv0 := b0vOfV_neg (n := n) hV.2
    have hch := b0Vchart_b0vOfV (by omega : 1 ≤ n) hV.2
    have hv : b0vOfV n V ∈ Ip := by
      refine ⟨?_,hv0⟩
      apply (b0Vchart_le_iff (n := n) (by omega) hu.2 hv0).1
      rw [hch]
      exact ((b0Vchart_le_iff (n := n) (by omega) hu.2 hvc0).2 hva.le).trans hV.1
    have hVe : V ∈ Ie := ⟨hV.1,hV.2.le.trans hV0.le⟩
    rw [hLemodel V hVe,hLpmodel _ hv]
    have hj := hJac _ hv (by simpa only [hch] using hVe)
    rw [hch] at hj
    rw [hj]
    simp only [fp,fe,toUV,hch]
    ring

end
end CriticalCollapse.MgEndA
