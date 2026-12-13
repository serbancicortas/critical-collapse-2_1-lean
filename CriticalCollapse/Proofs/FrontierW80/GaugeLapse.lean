module

public import CriticalCollapse.Proofs.FrontierMG.Radius
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.GT33Assembly
public import CriticalCollapse.Proofs.Prio15.ModelGauge
public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.LocPos.DataMass
public import CriticalCollapse.Proofs.EpsChainA.Lapse
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.EpsChainA.MassCoverage
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.MgEndA.Lapse

@[expose] public section
namespace CriticalCollapse.FrontierW80

open Set B0 B0ChainB B0x287 CextO DoubleNull Elem Eps290 EpsChainA GammaCe MgEndA
open scoped ContDiff

/-- Graph node MG-APP-DATA#gauge-lapse. The two
Def. 6.1 lapse prescriptions pull back the same model lapse by the
outgoing radius Jacobian. The centre has unit normalization, every
model development has the prescribed cone traces, and the exterior
lapse is classically C³ through the closed exterior cone interval. -/
theorem mgAppData_gaugeLapse
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {uIn V₀ κ : ℝ} (huIn : uIn < 0) (hV₀ : 0 < V₀)
    (hgap : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBG :
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hExt : ∀ p ∈ regionExt uIn V₀,
      κ/4 * |p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ/4 * |p.1|^(b0c n^2+2))
    {ε : ℝ} (hε : 0 < ε) (hεu : uEps ε ∈ Ico uIn 0) :
    let a := uEps ε
    let vC := b0vC n Λ a
    let VC := b0VC n Λ a
    let I := Ico a 0
    let J := Icc VC V₀
    let Rp := fun v => r (a,b0Vchart n v)
    let Pp := fun v => φ (a,b0Vchart n v)
    let Re := fun V => r (a,V)
    let Pe := fun V => φ (a,V)
    let H := fun V => 2 * Re V
    let Hp := fun v => 2 * Rp v
    let R := forwardRadius r V₀ ε
    let d := forwardDatum n r φ V₀ ε
    let L := Elem.dataOmega2 R d
    ∀ (O OB : ℝ → ℝ),
      (∀ v ∈ I, 0 < O v) → (∀ V ∈ J, 0 < OB V) → O a = 1 →
      (OB VC)^2 = 2*(n:ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*(O vC)^2 →
      (∀ v ∈ I, HasDerivWithinAt (fun s => Real.log ((O s)^2))
        (interiorLapseCoefficient a ε Rp Pp v) I v) →
      (∀ V ∈ J, HasDerivWithinAt (fun s => Real.log ((OB s)^2))
        (exteriorLapseCoefficient VC V₀ ε Re Pe V) J V) →
      (∀ V ∈ forwardConeInterval n V₀ ε,
        H V ∈ Icc 0 (2*R) ∧ Re V = H V/2 ∧ (1-ε)*Pe V = d (H V/2)) ∧
      ContDiffOn ℝ ∞ Hp I ∧ ContDiffOn ℝ 4 H J ∧
      (∀ V ∈ J, 0 < derivWithin H J V) ∧
      (∀ v ∈ I, (O v)^2 = derivWithin Hp I v * L (Rp v) ∧
        ((O v)^2)⁻¹ * derivWithin Rp I v = (L (Rp v))⁻¹ / 2) ∧
      (∀ V ∈ J, (OB V)^2 = derivWithin H J V * L (Re V) ∧
        ((OB V)^2)⁻¹ * derivWithin Re J V = (L (Re V))⁻¹ / 2) ∧
      HasDerivAt (inverseOutgoingChart n) (2*(n:ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)) VC ∧
      (∀ V ∈ Ico VC 0, (OB V)^2 = 2*(n:ℝ)*|V|^((2*n-1 : ℕ) : ℝ) *
        (O (inverseOutgoingChart n V))^2) ∧
      (∀ V ∈ Ico VC 0, ((OB V)^2)⁻¹ * derivWithin Re J V =
        ((O (inverseOutgoingChart n V))^2)⁻¹ * derivWithin Rp I (inverseOutgoingChart n V)) ∧
      derivWithin Hp I a = 1 ∧ O a = 1 ∧ L 0 = 1 ∧
      (∀ (k : ℕ) (D : Set (ℝ × ℝ)) (Ωd rd φd : ℝ × ℝ → ℝ),
        IsDevelopment k Λ R d D Ωd rd φd →
        Ωd (0,0) = 1 ∧
        ∀ v ∈ Icc 0 (2*R), rd (0,v) = v/2 ∧ φd (0,v) = d (v/2) ∧
          Ωd (0,v) = L (v/2) ∧
          partialU D rd (0,v) = -1/2 - |Λ| * ∫ ρ in (0:ℝ)..(v/2), L ρ * ρ ∧
          hawkingMass Λ D Ωd rd (0,v) = Elem.dataMass Λ R d (v/2)) ∧
      ContDiffOn ℝ 2 (exteriorLapseCoefficient VC V₀ ε Re Pe) J ∧
      ContDiffOn ℝ 3 OB J := by
  intro a vC VC I J Rp Pp Re Pe H Hp R d L O OB hO hOB hOa hMatch hRayp hRaye
  have hn₁ : 1 ≤ n := by omega
  have hav : a < vC := (b0Par_P1 n hn hΛ huIn).2 hgap a hεu
  have hvC : vC < 0 := b0vC_neg n hΛ hεu.2
  have hVC : VC < 0 := b0Vchart_neg hvC
  have hC : inverseOutgoingChart n VC = vC :=
    sourceChart_inverse hn₁ hvC
  have hstart : a < inverseOutgoingChart n VC := by rw [hC]; exact hav
  obtain ⟨hRp,hPp,hRe,hPe,hRpp,hRep,hRm,hPm,_⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn hV₀ hBG hExt hεu hVC hstart
  have hphys := mgApp_radiusPositive_of_inputs hn hΛ huIn hV₀ hBG hExt
  have hnt : ¬ HasTrappedCircle (b0P n uIn V₀) r := by
    rintro ⟨p,hp,hv⟩
    exact (not_lt_of_ge (hphys p hp).le) hv
  obtain ⟨hMono,hIm,_,_,_,_,_,_,_,_,_,hd⟩ :=
    FrontierMG.mgAppData_radiusMapData n hn Λ hΛ uIn V₀ huIn hV₀ hgap Ω r φ hBG.1
      (contDiffOn_infty.mpr fun k => (hBG.2.1 k).2.1)
      (fun u hu => ⟨(hBG.2.2 u hu).1,(hBG.2.2 u hu).2.2.2⟩) hnt ε hε hεu
  have hRealPower (V : ℝ) : |V|^(2*(n:ℝ)-1) = |V|^((2*n-1 : ℕ) : ℝ) := by
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul]
    norm_num
  have hMatch' : (OB VC)^2 = 2*(n:ℝ)*|VC|^(2*(n:ℝ)-1)*(O vC)^2 := by
    rwa [hRealPower]
  have ⟨hLp,hLe,_,hL0,_,hOBsqrt,_⟩ :=
    mgAppData_lapseSource_of_inputs hn hΛ huIn hV₀ hBG hExt hε hεu hgap
      (fun s => (O s)^2) (fun s => (OB s)^2)
      (fun s hs => sq_pos_of_pos (hO s hs)) (fun s hs => sq_pos_of_pos (hOB s hs))
      (by rw [hOa]; norm_num) hMatch' hRayp hRaye
  have hmap : MapsTo (fun V : ℝ => (a,V)) J (b0P n uIn V₀) := by
    intro V hV
    exact ⟨hεu.1,hεu.2,
      ((b0Vchart_le_iff hn₁ hεu.2 hvC).2 hav.le).trans hV.1,hV.2⟩
  have hde (V : ℝ) (hV : V ∈ J) :
      derivWithin Re J V = partialV (b0P n uIn V₀) r (a,V) :=
    (B0.hasDerivWithinAt_vslice
      (hBG.1.2.2.2.1.differentiableOn (by norm_num) _ (hmap hV)) hmap).derivWithin
        (uniqueDiffOn_Icc (hVC.trans hV₀) V hV)
  have hDH (V : ℝ) (hV : V ∈ J) :
      derivWithin H J V = 2 * derivWithin Re J V :=
    (((hRe.differentiableOn (by norm_num) V hV).hasDerivWithinAt).const_mul 2).derivWithin
      (uniqueDiffOn_Icc (hVC.trans hV₀) V hV)
  have hDHp (v : ℝ) (hv : v ∈ I) :
      derivWithin Hp I v = 2 * derivWithin Rp I v :=
    (((hRp.differentiableOn (by simp) v hv).hasDerivWithinAt).const_mul 2).derivWithin
      (uniqueDiffOn_Ico a 0 v hv)
  have havI : a ∈ I := ⟨le_rfl,hεu.2⟩
  have hpaper := B0ChainB.paperChart_solutionAndPartialV hn huIn hV₀ hBG.1
  have hpa : (a,a) ∈ b0D uIn := ⟨hεu.1,le_rfl,hεu.2⟩
  have hder0 :=
    (B0.hasDerivWithinAt_vslice
      ((hBG.2.1 1).2.1.differentiableOn one_ne_zero _ hpa)
      (fun v (hv : v ∈ I) => ⟨hεu.1,hv.1,hv.2⟩)).derivWithin
        (uniqueDiffOn_Ico a 0 a havI)
  have hcentre : derivWithin Hp I a = 1 := by
    rw [hDHp a havI]
    change derivWithin Rp I a = _ at hder0
    rw [hder0,hpaper.2 (a,a) hpa]
    change 2 * (partialV (b0P n uIn V₀) r (a,b0VGamma n a) /
          (2*(n:ℝ)*|b0VGamma n a|^(2*(n:ℝ)-1))) = 1
    rw [(hBG.2.2 a hεu).2.2.2]
    norm_num
  have hJac := inverseOutgoingChart_hasDerivAt n VC
  rw [outgoingJacobian_sourceFormula n hVC] at hJac
  have hOver := EpsChainA.nonCollapsingDataOnUEpsilonDefinition_overlapConsistency hn₁ hVC hV₀.le hstart.le
    (hRp.of_le (by simp)) (hPp.of_le (by simp))
    (hRe.of_le (by norm_num)) (hPe.of_le (by norm_num)) hRm hPm hRpp
    (fun s hs => sq_pos_of_pos (hO s hs)) (fun s hs => sq_pos_of_pos (hOB s hs))
    hRayp hRaye (by rw [outgoingJacobian_sourceFormula n hVC,hC]; exact hMatch)
  have hpJet (v : ℝ) (hv : v ∈ I) :
      (O v)^2 = derivWithin Hp I v * L (Rp v) ∧
      ((O v)^2)⁻¹ * derivWithin Rp I v = (L (Rp v))⁻¹ / 2 := by
    have h := hLp v hv
    change (O v)^2 = 2 * derivWithin Rp I v * L (Rp v) at h
    refine ⟨(hDHp v hv) ▸ h,?_⟩
    rw [h]
    have hpos : 0 < derivWithin Rp I v := hRpp v hv
    have hLpos : 0 < L (Rp v) := Elem.dataOmega2_pos R d (Rp v)
    field_simp [hpos.ne',hLpos.ne']
  have heJet (V : ℝ) (hV : V ∈ J) :
      (OB V)^2 = derivWithin H J V * L (Re V) ∧
      ((OB V)^2)⁻¹ * derivWithin Re J V = (L (Re V))⁻¹ / 2 := by
    have h := hLe V hV
    change (OB V)^2 = 2 * partialV (b0P n uIn V₀) r (a,V) * L (Re V) at h
    rw [← hde V hV] at h
    refine ⟨(hDH V hV) ▸ h,?_⟩
    rw [h]
    have hpos : 0 < derivWithin Re J V := hRep V hV
    have hLpos : 0 < L (Re V) := Elem.dataOmega2_pos R d (Re V)
    field_simp [hpos.ne',hLpos.ne']
  refine ⟨?_,contDiffOn_const.mul hRp,contDiffOn_const.mul hRe,
    fun V hV => by rw [hDH V hV]; exact mul_pos (by norm_num) (hRep V hV),
    hpJet,heJet,hJac,hOver,?_,hcentre,hOa,hL0,?_,
    exteriorLapseCoefficient_regular (hVC.trans hV₀) ε hRe hPe hRep,?_⟩
  · intro V hV
    have hRV : Re V ∈ Icc 0 R := by rw [← hIm]; exact ⟨V,hV,rfl⟩
    have hv : H V ∈ Icc 0 (2*R) := ⟨by dsimp [H]; linarith [hRV.1],by dsimp [H]; linarith [hRV.2]⟩
    have hhalf : H V/2 = Re V := by dsimp [H]; ring
    refine ⟨hv,hhalf.symm,?_⟩
    rw [hhalf]
    exact (forwardDatum_on_cone hMono.injOn hV).symm
  · intro V hV
    have hve : V ∈ J := ⟨hV.1,hV.2.le.trans hV₀.le⟩
    have hvp : inverseOutgoingChart n V ∈ I :=
      (inverseOutgoingChart_on_overlap hn₁ hVC hstart.le).2.1 hV
    have he : Re V = Rp (inverseOutgoingChart n V) := hRm V hV
    rw [(heJet V hve).2,(hpJet _ hvp).2,he]
  · intro k D Ωd rd φd hDev
    have h0 := Gt06b.gt06_coneOmegaFormula hDev
      (v := 0) ⟨le_rfl,by linarith [hDev.1]⟩
    refine ⟨by simpa using h0,?_⟩
    intro v hv
    have hrφ := Gt06b.gt06_coneRadiusAndScalar hDev (p := (0,v)) ⟨rfl,hv⟩
    have hmass := LocPos.mgDataMass hΛ hd hDev hv
    exact ⟨hrφ.1,hrφ.2,hmass.1,hmass.2.1,hmass.2.2⟩
  · exact hOBsqrt.congr fun V hV => by rw [Real.sqrt_sq_eq_abs,abs_of_pos (hOB V hV)]

end CriticalCollapse.FrontierW80
