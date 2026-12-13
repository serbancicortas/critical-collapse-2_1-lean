module

public import CriticalCollapse.Proofs.P66ExtA.Ingoing
public import CriticalCollapse.Proofs.Gt36.JetTransport
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set
set_option autoImplicit false

/-- P66-B, incoming radius weights. On the inherited cone the
perturbed first-strip radius power can be replaced by the background
power using a fixed factor determined by the physical exponent. -/
theorem incomingRadius_perturbed_weight {ε q u : ℝ} (hε : ε ∈ Ioc 0 1)
    (hq : 0 ≤ q) (hu : u ≤ Elem.uEps ε) :
    |u|^((1-ε)^2*q+2) ≤ (4 : ℝ)^q * |u|^(q+2) := by
  have hb := Elem.uEps_neg hε.1
  have hu0 := hu.trans_lt hb
  have hU := abs_pos.mpr hu0.ne
  have hBu : |Elem.uEps ε| ≤ |u| := by rw [abs_of_neg hb,abs_of_neg hu0]; linarith
  have hExp : -ε*(2-ε)*q ≤ 0 := by
    nlinarith [mul_nonneg (mul_nonneg hε.1.le (sub_nonneg.mpr (hε.2.trans (by norm_num : (1 : ℝ) ≤ 2)))) hq]
  have hBase := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hb.ne) hBu hExp
  have hCut : |Elem.uEps ε|^(-ε*(2-ε)*q) = (2 : ℝ)^((2-ε)*q) := by
    rw [Elem.bn01_abs_rpow]
    congr 1
    field_simp [hε.1.ne']
  rw [hCut] at hBase
  have hFour : (2 : ℝ)^((2-ε)*q) ≤ (4 : ℝ)^q := by
    rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hε.1.le hq]
  rw [show (1-ε)^2*q+2 = -ε*(2-ε)*q+(q+2) by ring,Real.rpow_add hU]
  exact mul_le_mul_of_nonneg_right (hBase.trans hFour) (by positivity)

/-- P66-B, P66-CLOSE §5.2. Propagate the radius and tangential-radius
asymptotics from the incoming edge of the closed negative strip to
zero. The power controlling the width absorbs the nondegenerate
radial-slope term. The mixed-radius equation propagates the tangential
row using the uniform radius and lapse bounds. -/
theorem incomingRadius_asymptotics_from_closedStrip
    {a b lo Λ q m A B M : ℝ} (hab : a < b) (hb : b < 0) (hlo : lo < 0)
    (hla : |a| ≤ 1) (hwidth : -lo ≤ 1) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hWeight : (-lo)^(m+1) ≤ M*|b|^(q+2))
    {Ω r φ : ℝ × ℝ → ℝ} :
    let D := Icc a b ×ˢ Icc lo 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 < r p) →
    (∀ p ∈ D, |partialV D r p| ≤ B*(|p.1|^(q+2)+|p.2|^m) ∧
      Ω p ≤ B*|p.1|^q ∧ |partialU D φ p| ≤ B*|p.1|^(-1 : ℝ)) →
    (∀ u ∈ Icc a b,
      |r (u,lo)+u/2| ≤ A*|u|^(q+2) ∧
      |partialU D r (u,lo)+1/2| ≤ A*|u|^(q+1)) →
    let R := A+B*(1+M)
    let C := max B (max R (A+(|Λ|/2)*B*(R+1)))
    ∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ C*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^(q+1) ∧
      (C*|a| ≤ 1/4 →
        |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4) := by
  intro D hSol hPos hRows hData R C u hu
  let U := |u|
  let L := -lo
  have hL : 0 < L := neg_pos.mpr hlo
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hU : 0 < U := abs_pos.mpr hu0.ne
  have hUb : |b| ≤ U := by
    dsimp [U]
    rw [abs_of_neg hb,abs_of_neg hu0]
    linarith [hu.2]
  have hUa : U ≤ |a| := by
    have ha0 := hab.trans hb
    dsimp [U]
    rw [abs_of_neg hu0,abs_of_neg ha0]
    linarith [hu.1]
  have hU1 := hUa.trans hla
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨hBase,hBaseU⟩ := hData u hu
  have hWeightU : L^(m+1) ≤ M*U^(q+2) :=
    hWeight.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg b) hUb (by linarith)) hM)
  have hIncrement (v : ℝ) (hv : v ∈ Icc lo 0) : |r (u,v)-r (u,lo)| ≤ B*(1+M)*U^(q+2) := by
    have hSub : Icc lo v ⊆ Icc lo (0 : ℝ) := Icc_subset_Icc_right hv.2
    have hDerivative (w : ℝ) (hw : w ∈ Icc lo v) :
        HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,w)) (Icc lo v) w :=
      (Calc.hasDerivWithinAt_slice_partialV hu
        (hSol.2.2.2.1.differentiableOn (by norm_num) (u,w) ⟨hu,hSub hw⟩)).mono hSub
    have hBound (w : ℝ) (hw : w ∈ Ico lo v) :
        ‖partialV D r (u,w)‖ ≤ B*(U^(q+2)+L^m) := by
      have hw0 := hSub (Ico_subset_Icc_self hw)
      have hAbs : |w| ≤ L := by
        rw [abs_of_nonpos hw0.2]
        dsimp [L]
        linarith [hw0.1]
      rw [Real.norm_eq_abs]
      exact (hRows (u,w) ⟨hu,hw0⟩).1.trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg w) hAbs hm)) hB)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hDerivative hBound
      v (right_mem_Icc.mpr hv.1)
    have hEq : L^m*L = L^(m+1) := by rw [Real.rpow_add hL,Real.rpow_one]
    rw [Real.norm_eq_abs] at h
    calc
      _ ≤ B*(U^(q+2)+L^m)*L :=
        h.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith [hv.2]) (by positivity))
      _ = B*(U^(q+2)*L+L^(m+1)) := by rw [← hEq]; ring
      _ ≤ B*(1+M)*U^(q+2) := by
        have hFirst : U^(q+2)*L ≤ U^(q+2) :=
          mul_le_of_le_one_right (by positivity) hwidth
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hFirst hWeightU) hB]
  have hRadius (v : ℝ) (hv : v ∈ Icc lo 0) : |r (u,v)+u/2| ≤ R*U^(q+2) := by
    calc
      _ = |(r (u,v)-r (u,lo))+(r (u,lo)+u/2)| := by ring_nf
      _ ≤ |r (u,v)-r (u,lo)|+|r (u,lo)+u/2| := abs_add_le _ _
      _ ≤ _ := by dsimp [R]; linarith only [hIncrement v hv,hBase]
  have hRadiusUpper (v : ℝ) (hv : v ∈ Icc lo 0) : r (u,v) ≤ (R+1)*U := by
    have hPow : U^(q+2) ≤ U := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1
        (by linarith : (1 : ℝ) ≤ q+2)
    have h := (le_abs_self (r (u,v)+u/2)).trans ((hRadius v hv).trans
      (mul_le_mul_of_nonneg_left hPow hR0))
    have hUeq : U = -u := abs_of_neg hu0
    linarith only [h,hUeq,hU]
  have hTransport := (Gt36.gt20_all_order_transport ordConnected_Icc ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
    (show (Icc lo (0 : ℝ)).Nontrivial from ⟨lo,⟨le_rfl,hlo.le⟩,0,⟨hlo.le,le_rfl⟩,hlo.ne⟩)
    hSol hPos).2 0 (by norm_num)
  let K := (|Λ|/2)*B*(R+1)
  have hRadiusU : |partialU D r (u,0)-partialU D r (u,lo)| ≤ K*U^(q+1) := by
    have hDeriv (v : ℝ) (hv : v ∈ Icc lo 0) :
        HasDerivWithinAt (fun w => partialU D r (u,w)) (Ode4.bn08RadiusSource Λ Ω r (u,v))
          (Icc lo 0) v := by
      simpa only [Nat.zero_add,Function.iterate_zero_apply,Function.iterate_one] using
        hTransport (u,v) ⟨hu,hv⟩
    have hForce (v : ℝ) (hv : v ∈ Ico lo 0) :
        ‖Ode4.bn08RadiusSource Λ Ω r (u,v)‖ ≤ K*U^(q+1) := by
      have hv' := Ico_subset_Icc_self hv
      have hΩ := hSol.2.2.2.2.2.1 (u,v) ⟨hu,hv'⟩
      rw [Real.norm_eq_abs]
      unfold Ode4.bn08RadiusSource
      rw [abs_div,abs_mul,abs_mul,show |(2 : ℝ)| = 2 from abs_of_pos two_pos,abs_of_pos hΩ,
        abs_of_pos (hPos (u,v) ⟨hu,hv'⟩),Real.rpow_add hU,Real.rpow_one]
      calc
        _ = (|Λ|/2)*Ω (u,v)*r (u,v) := by ring
        _ ≤ (|Λ|/2)*(B*U^q)*((R+1)*U) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hRows (u,v) ⟨hu,hv'⟩).2.1 (by positivity))
            (hRadiusUpper v hv') (hPos (u,v) ⟨hu,hv'⟩).le (by positivity)
        _ = _ := by dsimp [K]; ring
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hDeriv hForce
      0 (right_mem_Icc.mpr hlo.le)
    rw [Real.norm_eq_abs,zero_sub] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hwidth)
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  have hUrow : |partialU D r (u,0)+1/2| ≤ C*U^(q+1) := by
    calc
      _ = |(partialU D r (u,0)-partialU D r (u,lo))+(partialU D r (u,lo)+1/2)| := by ring_nf
      _ ≤ |partialU D r (u,0)-partialU D r (u,lo)|+|partialU D r (u,lo)+1/2| :=
        abs_add_le _ _
      _ ≤ (A+K)*U^(q+1) := by linarith only [hRadiusU,hBaseU]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right R (A+K)).trans (le_max_right B _)) (by positivity)
  have hRrow : |r (u,0)+u/2| ≤ C*U^(q+2) :=
    (hRadius 0 ⟨hlo.le,le_rfl⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left R (A+K)).trans (le_max_right B _)) (by positivity))
  refine ⟨((hRows (u,0) ⟨hu,hlo.le,le_rfl⟩).2.2).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),hRrow,hUrow,?_⟩
  intro hSmall
  have hPow : U^(q+1) ≤ U := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : (1 : ℝ) ≤ q+1)
  have hSmallU : C*U^(q+1) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (hPow.trans hUa) hC).trans hSmall
  have hExp : q+1+1 = q+2 := by ring
  exact ingoingComparability hu0 hC hSmallU (by rwa [hExp]) hUrow

/-- P66-B, first-strip route to the incoming bootstrap rows. The real
perturbed radius exponent and quadratic tangential error at the lower
edge propagate to the unperturbed exterior weights at zero. The
standing lower-edge, strip and width coefficients precede the cone
smallness condition. -/
theorem incomingRadius_asymptotics_from_perturbed_trace
    {a lo Λ q m A₀ B M ε : ℝ} (hε : ε ∈ Ioc 0 1) (ha : a < Elem.uEps ε)
    (hlo : lo < 0) (hla : |a| ≤ 1) (hwidth : -lo ≤ 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hm : 0 ≤ m) (hA₀ : 0 ≤ A₀) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hWeight : (-lo)^(m+1) ≤ M*|Elem.uEps ε|^(q+2))
    {Ω r φ : ℝ × ℝ → ℝ} :
    let I := Icc a (Elem.uEps ε)
    let D := I ×ˢ Icc lo 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, 0 < r p) →
    (∀ p ∈ D, |partialV D r p| ≤ B*(|p.1|^(q+2)+|p.2|^m) ∧
      Ω p ≤ B*|p.1|^q ∧ |partialU D φ p| ≤ B*|p.1|^(-1 : ℝ)) →
    (∀ u ∈ I,
      |r (u,lo)+u/2| ≤ A₀*|u|^((1-ε)^2*q+2) ∧
      |partialU D r (u,lo)+1/2| ≤ A₀*|u|^(2 : ℝ)) →
    let A := A₀*(4 : ℝ)^q
    let R := A+B*(1+M)
    let C := max B (max R (A+(|Λ|/2)*B*(R+1)))
    C*|a| ≤ 1/4 →
    ∀ u ∈ I,
      |partialU D φ (u,0)| ≤ C*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ C*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4 := by
  intro I D hSol hPos hRows hData A R C hSmall
  have hb := Elem.uEps_neg hε.1
  have hBase (u : ℝ) (hu : u ∈ I) :
      |r (u,lo)+u/2| ≤ A*|u|^(q+2) ∧
      |partialU D r (u,lo)+1/2| ≤ A*|u|^(q+1) := by
    have hU0 : u < 0 := hu.2.trans_lt hb
    have hUa : |u| ≤ |a| := by
      rw [abs_of_neg hU0,abs_of_neg (ha.trans hb)]
      linarith [hu.1]
    have hEx : |u|^(2 : ℝ) ≤ |u|^(q+1) :=
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hU0.ne) (hUa.trans hla) (by linarith [hq.2])
    have hA : A₀ ≤ A := by
      dsimp [A]
      exact le_mul_of_one_le_right hA₀ (Real.one_le_rpow (by norm_num) hq.1)
    refine ⟨(hData u hu).1.trans ?_,(hData u hu).2.trans ?_⟩
    · simpa only [A,mul_assoc] using
        mul_le_mul_of_nonneg_left (incomingRadius_perturbed_weight hε hq.1 hu.2) hA₀
    · exact mul_le_mul hA hEx (by positivity) (by positivity)
  intro u hu
  obtain ⟨hφ,hr,hru,hComp⟩ := incomingRadius_asymptotics_from_closedStrip
    ha hb hlo hla hwidth hq.1 hm (by dsimp [A]; positivity) hB hM hWeight
    hSol hPos hRows hBase u hu
  exact ⟨hφ,hr,hru,hComp hSmall⟩

end CriticalCollapse.P66ExtA
