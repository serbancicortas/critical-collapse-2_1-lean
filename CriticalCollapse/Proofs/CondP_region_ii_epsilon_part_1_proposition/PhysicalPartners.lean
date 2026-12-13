module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedIncomingSeam
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedSignedRegionI
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ClosedBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SharpRadius
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.StructuralExistence
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
import CriticalCollapse.Proofs.RrChainA.ClippedClosure

@[expose] public section
namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 Geom NCData O2Chain RrChainC Rrx294 FirstStripMargin
set_option autoImplicit false

/-- Proposition 6.4, physical incoming range. The signed Region I integral
dominates the mixed-radius error on the first strip at small incoming times.
This holds for every solution with the prescribed centre and terminal data. -/
theorem firstStrip_prescribedPhysicalPartners {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) (0 : ℝ), ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
    HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    (∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 a)),
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps a t c Λ ε
      let S := RrChainC.firstStrip c Λ a ε
      let D := I ∪ S
      ∀ Ωe re φe : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D Ωe re φe →
      HasCenterData D (phiCenterLog d) Ωe re φe →
      (∀ v, (t,v) ∈ D → re (t,v) = rb (toUV n (t,v)) ∧
        φe (t,v) = (1-ε)*φb (toUV n (t,v))) →
      (∀ p ∈ D, 0 < partialV D re p) →
      re (a,epsilonSeam c Λ ε) < rb (a,0) ∧
      ∀ v, (a,v) ∈ S → ∃ v', (a,v') ∈ b0D a ∧ re (a,v) = rb (toUV n (a,v')) := by
  intro c
  obtain ⟨ηw,hw,_,weak⟩ := firstStrip_prescribedClosedBootstrap n hn Λ hΛ
  obtain ⟨ηr,hr,_,sharp⟩ := firstStrip_prescribedSharpRadius n hn Λ hΛ
  let η := min ηw (min ηr (1-c^2))
  have hc₁ := (b0Par_c_sq_mem n hn).1.2
  have hη : 0 < η := lt_min hw (lt_min hr (sub_pos.mpr hc₁))
  let θ := η/(40*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 < 40*(n:ℝ) := by linarith
  have hθ : 0 < θ := div_pos hη (by linarith)
  have hθ₁ : θ < 1-c^2 := (div_lt_self hη hden).trans_le
    (min_le_of_right_le (min_le_right _ _))
  obtain ⟨C₀,h₀,_,_,_,_,Uw,hUw,Ew,hEw,_,W⟩ := weak η ⟨hη,min_le_left _ _⟩
  obtain ⟨Cr,hCr,Ur,hUr,Er,hEr,_,R⟩ := sharp η
    ⟨hη,min_le_of_right_le (min_le_left _ _)⟩ C₀ h₀
  obtain ⟨B,hB,Ub,hUb,Eb,hEb,Bg⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨Ui,hUi,Ei,hEi,k,hk,RI⟩ := prescribedRegionI_signedSection hn hΛ
  obtain ⟨Ug,hUg,order⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨Um,hUm,margin⟩ := mainNoncollapsingProposition_lowerPartners_of_signedForcing
    hn hΛ hθ.le hθ₁ hk hB.le (mul_nonneg hCr.le (inv_nonneg.mpr hθ.le))
  let U := min Ug (min Ui (min Ub (min Uw (min Ur Um))))
  let E := min (1/16) (min Ei (min Eb (min Ew Er)))
  refine ⟨U,lt_min hUg.1 (lt_min hUi (lt_min hUb (lt_min hUw (lt_min hUr hUm)))),
    E,lt_min (by norm_num) (lt_min hEi (lt_min hEb (lt_min hEw hEr))),?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc hpos ε he t d I S D Ωe re φe hse hce htr hpe
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have e16 := cut (Z := 1/16) (min_le_left _ _)
  have hε16 := e16.2.trans_le (min_le_left _ _)
  obtain ⟨ht,width,thick⟩ := order c (b0c_sq_eq n hn) a (cone (min_le_left _ _)) ε e16
  have hd : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  have hdiff : UniqueDiffOn ℝ I := by
    apply RrChainA.r63b3_regionIEps_uniqueDiff ht (uEps_neg he.1) hΛ hd
    have gap := width a ⟨le_rfl,ht.le⟩
    rw [RrChainA.rrP_curveFormula hd] at gap
    apply (mul_lt_mul_iff_left₀ (abs_pos.mpr ha.2.ne)).mp
    rw [one_mul,mul_assoc,← Real.rpow_add_one (abs_ne_zero.mpr ha.2.ne),
      show (cEps c ε)^2 + 1 + 1 = (cEps c ε)^2 + 2 by ring]
    simpa only [abs_of_neg ha.2,neg_neg] using neg_lt_neg gap
  have hID : I ⊆ D := subset_union_left
  have hSD : S ⊆ D := subset_union_right
  have hci := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hse) hce hID hdiff
  have trI := fun v (hv : (t,v) ∈ I) => htr v (hID hv)
  have signed := RI a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) Ωe re φe (Model2.isDoubleNullSolution_mono hse hID hdiff) hci trI
  let s := epsilonSeam c Λ ε
  have hneg : s < 0 := vCurveEps_neg c Λ ε t hΛ
    (mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne') (uEps_neg he.1)
  have hK : D = kM a t s := by
    have hu := firstStrip_frozenMixedDomain (c := c) (uIn := a) hΛ (b0Par_c_pos n hn)
      (show ε ∈ Ioo 0 1 from ⟨he.1,by linarith⟩)
      (by simpa only [Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps] using fun u hu => (width u hu).le)
    have hz := firstStrip_frozenCarrier c Λ a ε
      (by simpa only [s,epsilonSeam,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps,t] using hneg)
    simpa only [frozenRegionIEps_eq,hz,epsilonSeam,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps,
      s,t,I,S,D] using hu.1
  have hDB : D ⊆ b0D a := fun p hp => by
    have hm := hK ▸ hp
    exact ⟨hm.1,hm.2.2.1,hm.2.2.2.trans_lt hneg⟩
  have weakRows := W a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) Ωe re φe ht hDB hse hce hci trI (fun p hp => hpe p (hSD hp))
  have logs := fun p (hp : p ∈ S) => (weakRows p hp).2.2
  have sharpRows := R a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) D Ωe re φe hSD hID hse hce trI (fun p hp => hpe p (hSD hp)) logs
  have coeff := Bg a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    ⟨he.1,(cut (Z := Eb) (by simp [E,min_le_iff])).2.trans_le (min_le_left _ _)⟩
  have htS : (t,s) ∈ D := hK.symm ▸ (show (t,s) ∈ kM a t s from
    ⟨ht.le,le_rfl,(width t ⟨ht.le,le_rfl⟩).le,le_rfl⟩)
  have M := margin a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc hpos ε e16 Ωe re φe
    (hK ▸ hse) (hK ▸ hce) (hK ▸ hpe) (htr s htS).1 signed
  suffices h : re (a,s) < rb (a,0) ∧
      ∀ v ∈ Icc a s, ∃ v', (a,v') ∈ b0D a ∧ re (a,v) = rb (toUV n (a,v')) by
    exact ⟨h.1,fun v hv => h.2 v ⟨(hDB (hSD hv)).2.1,hv.2⟩⟩
  apply M
  intro p hp
  have data := coeff p hp
  obtain ⟨_,_,hm,hmEq⟩ := sharpRows (toUV n p) ⟨p,hp,rfl⟩
  have iv : (p.1,b0vOfV n (toUV n p).2) = p :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hp.2.trans_lt hneg))
  have hposR : 0 < (rb ∘ toUV n) p :=
    (div_pos (abs_pos.mpr (hp.1.2.1.trans_lt (uEps_neg he.1)).ne) (by norm_num : (0:ℝ)<3)).trans_le data.2.2.1
  refine ⟨hposR,data.2.2.2.1,data.2.2.2.2.2.2.2.1,?_⟩
  rw [hmEq] at hm
  have hkEq : kM a (uEps ε) (epsilonSeam (b0c n) Λ ε) = D := hK.symm
  have cancel (x : ℝ) : 1 + (x - 1) = x := by ring
  simpa only [hkEq,toUV,Function.comp_apply,b0vOfV_b0Vchart hn (hp.2.trans_lt hneg),Prod.mk.eta,cancel] using hm

end CriticalCollapse.Cond
