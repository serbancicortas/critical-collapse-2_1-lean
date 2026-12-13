module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Ria279.ClippedEpsDomainSeven
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section
namespace CriticalCollapse.FrontierSeam
open Set Geom LocRi191 NCData Ria279 GammaCe DoubleNull Model2
open scoped ContDiff

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.1): the outgoing radius and
scalar data and the vertex lapse determine the lapse on the cone. -/
private theorem prescribedConeLapse_eq {P Q : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} {Λ t a b : ℝ}
    (hab : a < b)
    (hP : IsDoubleNullSolution 2 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 2 Λ Q Ω' r' φ')
    (hConeP : ∀ V ∈ Icc a b, (t,V) ∈ P)
    (hConeQ : ∀ V ∈ Icc a b, (t,V) ∈ Q)
    (hr : ∀ V ∈ Icc a b, r (t,V) = r' (t,V))
    (hφ : ∀ V ∈ Icc a b, φ (t,V) = φ' (t,V))
    (hrV : ∀ V ∈ Icc a b, 0 < partialV Q r' (t,V))
    (hΩ : Ω (t,a) = Ω' (t,a)) :
    ∀ V ∈ Icc a b, Ω (t,V) = Ω' (t,V) := by
  have rEq (V : ℝ) (hV : V ∈ Icc a b) :
      partialV P r (t,V) = partialV Q r' (t,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data hab hConeQ hConeP
      (hQ.2.2.2.1.differentiableOn (by norm_num))
      (hP.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hr x hx) hV
  have φEq (V : ℝ) (hV : V ∈ Icc a b) :
      partialV P φ (t,V) = partialV Q φ' (t,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data hab hConeQ hConeP
      (hQ.2.2.2.2.1.differentiableOn (by norm_num))
      (hP.2.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hφ x hx) hV
  have rPos (V : ℝ) (hV : V ∈ Icc a b) : 0 < partialV P r (t,V) := by
    rw [rEq V hV]
    exact hrV V hV
  let f := fun V => Real.log (Ω (t,V)/partialV P r (t,V))
  let g := fun V => Real.log (Ω' (t,V)/partialV Q r' (t,V))
  have coneLogDerivative {D : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 2 Λ D O R F)
      (hCone : ∀ x ∈ Icc a b, (t,x) ∈ D)
      (hR : ∀ x ∈ Icc a b, 0 < partialV D R (t,x))
      {x : ℝ} (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => Real.log (O (t,y)/partialV D R (t,y)))
        (R (t,x)*(partialV D F (t,x))^2/partialV D R (t,x)) (Icc a b) x := by
    have hp := hCone x hx
    have hv := (contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 R D) hs.2.1).differentiableOn
        one_ne_zero _ hp
    have hO : DifferentiableWithinAt ℝ O D (t,x) :=
      hs.2.2.1.differentiableOn (by norm_num) _ hp
    have hq : DifferentiableWithinAt ℝ (fun q => O q / partialV D R q) D (t,x) := by
      rw [show (fun q => O q / partialV D R q) = O * (partialV D R)⁻¹ from
        funext (fun q => div_eq_mul_inv (O q) (partialV D R q))]
      exact hO.mul (hv.inv (hR x hx).ne')
    have hlog := hq.log (div_ne_zero (hs.2.2.2.2.2.1 _ hp).ne' (hR x hx).ne')
    have h := trace_hasDerivWithinAt hCone hlog
    have hEq := Ident.pDvLogGamma_fst hs hp (hR x hx).ne'
    simp only [renormLapse] at hEq
    rwa [hEq] at h
  have df (V : ℝ) (hV : V ∈ Icc a b) : HasDerivWithinAt f
      (r' (t,V)*(partialV Q φ' (t,V))^2/partialV Q r' (t,V)) (Icc a b) V := by
    have h := coneLogDerivative hP hConeP rPos hV
    rw [hr V hV,rEq V hV,φEq V hV] at h
    exact h
  have dg (V : ℝ) (hV : V ∈ Icc a b) : HasDerivWithinAt g
      (r' (t,V)*(partialV Q φ' (t,V))^2/partialV Q r' (t,V)) (Icc a b) V :=
    coneLogDerivative hQ hConeQ hrV hV
  have hbase : f a = g a := by
    dsimp [f,g]
    rw [hΩ,rEq a ⟨le_rfl,hab.le⟩]
  have hLogs : ∀ V ∈ Icc a b, f V = g V :=
    eq_of_has_deriv_right_eq
      (fun V hV => (df V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (dg V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (df V hV).continuousWithinAt)
      (fun V hV => (dg V hV).continuousWithinAt) hbase
  intro V hV
  have hEq := hLogs V hV
  dsimp [f,g] at hEq
  have hO := hP.2.2.2.2.2.1 (t,V) (hConeP V hV)
  have hO' := hQ.2.2.2.2.2.1 (t,V) (hConeQ V hV)
  have hquot : Ω (t,V)/partialV P r (t,V) =
      Ω' (t,V)/partialV Q r' (t,V) :=
    Real.log_injOn_pos (div_pos hO (rPos V hV)) (div_pos hO' (hrV V hV)) hEq
  rw [rEq V hV] at hquot
  exact (div_left_inj' (hrV V hV).ne').mp hquot

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.1): below the seam, uniqueness
on each compact centre triangle identifies the two solutions. -/
private theorem prescribedRegionI_belowCone_eq {uIn t c Λ eps : ℝ}
    {F : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < 0) :
    let RI := regionIEps uIn t c Λ eps
    IsDoubleNullSolution 2 Λ RI Ω r φ →
    IsDoubleNullSolution 2 Λ RI Ω' r' φ' →
    HasCenterData RI F Ω r φ → HasCenterData RI F Ω' r' φ' →
    ∀ p ∈ RI, p.2 ≤ t →
      Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p ∧ partialV RI r p = partialV RI r' p := by
  intro RI hSol hSol' hCentre hCentre' p hp hpTop
  rcases hp.2.2.1.lt_or_eq with hOff | hAxis
  · let T := CentreExt.centreTriangle p.1 p.2
    have hT : T ⊆ RI := by
      intro q hq
      exact r63b3srcClipped_epsContainment7 ht hp
        ⟨hq.1,le_min hq.2.1 (hq.2.1.trans (hq.2.2.trans hpTop)),hq.2.2⟩
    have hUD := CentreExt.uniqueDiffOn_centreTriangle hOff
    have tri {O R P : ℝ × ℝ → ℝ}
        (hs : IsDoubleNullSolution 2 Λ RI O R P) (hc : HasCenterData RI F O R P) :
        P52gData.TriangleClass Λ p.1 p.2 F O R P := by
      have hS := Model2.isDoubleNullSolution_mono hs hT hUD
      have hLine (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (s,s) ∈ T := ⟨hs.1,le_rfl,hs.2⟩
      refine ⟨hS.2.2.1,hS.2.2.2.1.of_le (by norm_num),hS.2.2.2.2.1,
        hS.2.2.2.2.2.1,hS.2.2.2.2.2.2,?_,?_,?_,?_⟩
      · intro s hs
        exact (hc.1 _ (hT (hLine s hs))).2.mpr rfl
      · intro s hsI
        rw [Model2.partialV_subset hT hUD (hLine s hsI)
          (hs.2.2.2.1.differentiableOn (by norm_num) _ (hT (hLine s hsI)))]
        exact (hc.2 _ (hT (hLine s hsI)) rfl).1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.2.2.2.1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.1
    obtain ⟨hO,hR,hP⟩ := P52gData.stripUniq_triangle hΛ hOff (tri hSol hCentre) (tri hSol' hCentre')
    have hpT : p ∈ T := ⟨le_rfl,hOff.le,le_rfl⟩
    refine ⟨hO hpT,hR hpT,hP hpT,?_⟩
    rw [← Model2.partialV_subset hT hUD hpT (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp),
        ← Model2.partialV_subset hT hUD hpT (hSol'.2.2.2.1.differentiableOn (by norm_num) _ hp)]
    exact DoubleNull.partialV_congr hR hpT
  · have hC := hCentre.2 p hp hAxis
    have hC' := hCentre'.2 p hp hAxis
    exact ⟨hC.2.2.2.2.1.trans hC'.2.2.2.2.1.symm,
      ((hCentre.1 p hp).2.mpr hAxis).trans (((hCentre'.1 p hp).2.mpr hAxis).symm),
      hC.2.1.trans hC'.2.1.symm,hC.1.trans hC'.1.symm⟩

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.1): prescribed centre and cone
data identify a C² development with the regular regional solution,
including the matching-curve boundary. -/
theorem prescribedRegionI_eq_of_C2 {uIn t c Λ eps : ℝ}
    {F : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < 0) (hut : uIn ≤ t)
    (hTop : t < vCurveEps c Λ eps t) :
    let b := vCurveEps c Λ eps t
    let RI := regionIEps uIn t c Λ eps
    IsDoubleNullSolution 2 Λ RI Ω r φ →
    IsDoubleNullSolution 2 Λ RI Ω' r' φ' →
    HasCenterData RI F Ω r φ → HasCenterData RI F Ω' r' φ' →
    (∀ v ∈ Icc t b, r (t,v) = r' (t,v)) →
    (∀ v ∈ Icc t b, φ (t,v) = φ' (t,v)) →
    (∀ v ∈ Icc t b, 0 < partialV RI r' (t,v)) →
    ∀ p ∈ RI, Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  intro b RI hSol hSol' hCentre hCentre' hR hP hV p hp
  by_cases hpLow : p.2 ≤ t
  · obtain ⟨hO,hR',hP',_⟩ := prescribedRegionI_belowCone_eq hΛ ht hSol hSol' hCentre hCentre' p hp hpLow
    exact ⟨hO,hR',hP'⟩
  have htp := lt_of_not_ge hpLow
  have hCone (v : ℝ) (hv : v ∈ Icc t b) : (t,v) ∈ RI :=
    ⟨hut,le_rfl,hv.1,hv.2⟩
  have hAxis := hCone t ⟨le_rfl,hTop.le⟩
  have hΩ0 : Ω (t,t) = Ω' (t,t) :=
    (hCentre.2 (t,t) hAxis rfl).2.2.2.2.1.trans
      (hCentre'.2 (t,t) hAxis rfl).2.2.2.2.1.symm
  have hO := prescribedConeLapse_eq hTop hSol hSol' hCone hCone hR hP hV hΩ0
  have hpTop : p.2 ≤ b := by
    have hAbs : |t| ≤ |p.1| := by
      rw [abs_of_neg ht,abs_of_neg (hp.2.1.trans_lt ht)]
      exact neg_le_neg hp.2.1
    have hExp : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by
      unfold alphaEps
      positivity
    have hPow := Real.rpow_le_rpow (abs_nonneg t) hAbs hExp
    have hCurve := mul_le_mul_of_nonneg_left hPow
      (show 0 ≤ (4:ℝ)^(zEps c eps)*|Λ|^(1/(cEps c eps)^2) by positivity)
    have h := hp.2.2.2
    change p.2 ≤ vCurveEps c Λ eps p.1 at h
    dsimp [b,vCurveEps] at h ⊢
    nlinarith only [hCurve,h]
  rcases hp.2.1.lt_or_eq with hpu | hpu
  · let Q := kM p.1 t p.2
    have hQ := gtContU_uniqueDiff_kM hpu htp
    have hSub : Q ⊆ RI := fun q hq =>
      r63b3srcClipped_epsContainment7 ht hp
        ⟨hq.1,le_min hq.2.2.1 hq.2.1,hq.2.2.2⟩
    have cData {O R P : ℝ × ℝ → ℝ}
        (hs : IsDoubleNullSolution 2 Λ RI O R P) (hc : HasCenterData RI F O R P)
        (s : ℝ) (hsI : s ∈ Icc p.1 t) :
        R (s,s) = 0 ∧ partialV Q R (s,s) = 1/2 ∧ O (s,s) = 1 ∧ P (s,s) = F s := by
      have hsQ : (s,s) ∈ Q := ⟨hsI.1,hsI.2,le_rfl,hsI.2.trans htp.le⟩
      have hsRI := hSub hsQ
      have hd := hc.2 (s,s) hsRI rfl
      refine ⟨(hc.1 (s,s) hsRI).2.mpr rfl,?_,hd.2.2.2.2.1,hd.2.1⟩
      rw [Model2.partialV_subset hSub hQ hsQ (hs.2.2.2.1.differentiableOn (by norm_num) _ hsRI)]
      exact hd.1
    have pos {O R P : ℝ × ℝ → ℝ} (hc : HasCenterData RI F O R P)
        (q : ℝ × ℝ) (hq : q ∈ Q) (hOff : q ∉ centerLine) : 0 < R q :=
      lt_of_le_of_ne (hc.1 q (hSub hq)).1
        (fun hz => hOff ((hc.1 q (hSub hq)).2.mp hz.symm))
    have hh := Bnc181.bnc04p_core hΛ hpu htp
      (gtContU_solution_two (Model2.isDoubleNullSolution_mono hSol hSub hQ))
      (gtContU_solution_two (Model2.isDoubleNullSolution_mono hSol' hSub hQ))
      (pos hCentre) (pos hCentre')
      (fun s hs => (cData hSol hCentre s hs).1) (fun s hs => (cData hSol' hCentre' s hs).1)
      (fun s hs => (cData hSol hCentre s hs).2.1) (fun s hs => (cData hSol' hCentre' s hs).2.1)
      (fun s hs => (cData hSol hCentre s hs).2.2.1) (fun s hs => (cData hSol' hCentre' s hs).2.2.1)
      (fun s hs => (cData hSol hCentre s hs).2.2.2) (fun s hs => (cData hSol' hCentre' s hs).2.2.2)
      (fun v hv =>
        have hvb : v ∈ Icc t b := ⟨hv.1,hv.2.trans hpTop⟩
        ⟨hO v hvb,hR v hvb,hP v hvb⟩)
    have hpQ : p ∈ Q := ⟨le_rfl,hp.2.1,hp.2.2.1,le_rfl⟩
    exact ⟨hh.1 hpQ,hh.2.1 hpQ,hh.2.2 hpQ⟩
  · have hv : p.2 ∈ Icc t b := ⟨htp.le,hpTop⟩
    have hpEq : p = (t,p.2) := Prod.ext hpu rfl
    exact hpEq.symm ▸ ⟨hO p.2 hv,hR p.2 hv,hP p.2 hv⟩

end CriticalCollapse.FrontierSeam
