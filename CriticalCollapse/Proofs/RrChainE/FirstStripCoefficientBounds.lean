module

public import CriticalCollapse.Proofs.RrChainE.FirstStripQuotientCoefficients

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.5): the first-strip radius and
chart estimates give all five pointwise transport coefficient bounds.
The two outgoing quotients correspond to the perturbed and common
charts, respectively. Here w and v are the absolute null coordinates
and S is the positive outgoing radius majorant. -/
theorem rr64c1_coefficientBounds {a theta w v S eps A r rE ru ruE rv delta mu : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hv : 0 < v)
    (haLower : -1 ≤ a) (ha : a ≤ 1) (ht : 0 ≤ theta) (hS : 0 ≤ S)
    (hA : 1 ≤ A) (he : |eps| ≤ 1)
    (hr : 0 < r) (hrE : 0 < rE)
    (hR : r⁻¹ ≤ A*w^(-1 : ℝ)) (hRE : rE⁻¹ ≤ A*w^(-1 : ℝ))
    (hR0 : |r-w/2| ≤ A*w^(a+2)) (hU0 : |ru+1/2| ≤ A*w^2)
    (hRU : |ru| ≤ A)
    (hDR : |rE-r| ≤ A*|eps| *w^(a+2-theta))
    (hDU : |ruE-ru| ≤ A*|eps| *w^(2-theta))
    (hV : |rv| ≤ A*S) (hExp : Real.exp delta ≤ A)
    (hLog : |Real.exp delta-1| ≤ A*|eps| *w^(-theta))
    (hMu : |mu⁻¹| ≤ A) (hMuDiff : |mu⁻¹-1| ≤ A*|eps| *v^(-theta)) :
    let C := 4*A^5
    let au := ru/r
    let auE := ruE/rE
    let bv := rv/r
    let bvE := Real.exp delta*rv/rE
    |-auE-1/w| ≤ C*w^(a-theta) ∧
    |bvE| ≤ C*S*w^(-1 : ℝ) ∧
    |bvE-bv| ≤ C*|eps| *w^(-1-theta)*S ∧
    |mu⁻¹*bvE-bv| ≤ C*|eps| *(w^(-theta)+v^(-theta))*S*w^(-1 : ℝ) ∧
    |auE*mu⁻¹-au| ≤ C*|eps| *(w^(a-theta)+w^(-1 : ℝ)*v^(-theta)) ∧
    |auE-au| ≤ C*|eps| *w^(a-theta) := by
  intro C au auE bv bvE
  have hA0 : 0 ≤ A := by linarith
  have hA23 : A^2 ≤ A^3 := by
    convert mul_le_mul_of_nonneg_right hA (pow_nonneg hA0 2) using 1 <;> ring
  have hA34 : A^3 ≤ A^4 := by
    convert mul_le_mul_of_nonneg_right hA (pow_nonneg hA0 3) using 1 <;> ring
  have powerOrder {x y : ℝ} (h : x ≤ y) : w^y ≤ w^x :=
    Real.rpow_le_rpow_of_exponent_ge hw hw1 h
  have powerAdd (x y : ℝ) : w^x*w^y = w^(x+y) := (Real.rpow_add hw x y).symm
  have hinv : w⁻¹ = w^(-1 : ℝ) := by rw [Real.rpow_neg_one]
  have hRv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hREv : 0 ≤ rE⁻¹ := inv_nonneg.mpr hrE.le
  have hInvProd : r⁻¹*rE⁻¹ ≤ A^2*w^(-2 : ℝ) := by
    calc
      _ ≤ (A*w^(-1 : ℝ))*(A*w^(-1 : ℝ)) :=
        mul_le_mul hR hRE hREv (by positivity)
      _ = A^2*(w^(-1 : ℝ)*w^(-1 : ℝ)) := by ring
      _ = _ := by rw [powerAdd]; norm_num
  have hRerr : |rE-r| *(r⁻¹*rE⁻¹) ≤ A^3*|eps| *w^(a-theta) := by
    calc
      _ ≤ (A*|eps| *w^(a+2-theta))*(A^2*w^(-2 : ℝ)) :=
        mul_le_mul hDR hInvProd (by positivity) (by positivity)
      _ = A^3*|eps| *(w^(a+2-theta)*w^(-2 : ℝ)) := by ring
      _ = _ := by
        rw [powerAdd]
        congr 2
        ring
  have hUerr : |ruE-ru| *rE⁻¹ ≤ A^2*|eps| *w^(a-theta) := by
    calc
      _ ≤ (A*|eps| *w^(2-theta))*(A*w^(-1 : ℝ)) :=
        mul_le_mul hDU hRE hREv (by positivity)
      _ = A^2*|eps| *(w^(2-theta)*w^(-1 : ℝ)) := by ring
      _ ≤ _ := by
        rw [powerAdd]
        exact mul_le_mul_of_nonneg_left (powerOrder (by linarith)) (by positivity)
  have hUraw : |auE-au| ≤ |ruE-ru| *rE⁻¹+|ru| *(|rE-r| *(r⁻¹*rE⁻¹)) := by
    rw [show auE-au = (ruE-ru)*rE⁻¹+ru*((r-rE)*(r⁻¹*rE⁻¹)) by
      dsimp [auE,au]
      field_simp
      ring]
    simpa only [abs_mul,abs_inv,abs_of_pos hr,abs_of_pos hrE,abs_sub_comm r rE]
      using abs_add_le ((ruE-ru)*rE⁻¹) (ru*((r-rE)*(r⁻¹*rE⁻¹)))
  have hU : |auE-au| ≤ (A^2+A^4)*|eps| *w^(a-theta) := by
    refine hUraw.trans ?_
    calc
      _ ≤ (A^2*|eps| *w^(a-theta))+A*(A^3*|eps| *w^(a-theta)) :=
        add_le_add hUerr (mul_le_mul hRU hRerr (by positivity) hA0)
      _ = _ := by ring
  have hBasic : |-au-1/w| ≤ (2*A^2)*w^(a-theta) := by
    have hN : |-(ru+1/2)-(r-w/2)/w| ≤ (A+A)*w^(a+1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg,abs_div,abs_of_pos hw,div_eq_mul_inv |r-w/2| w,hinv]
      have h1 := hU0.trans (mul_le_mul_of_nonneg_left
        (show w^2 ≤ w^(a+1) by simpa [Real.rpow_natCast] using powerOrder (x := a+1) (y := 2) (by linarith)) hA0)
      have h2 := mul_le_mul_of_nonneg_right hR0 (Real.rpow_nonneg hw.le (-1))
      rw [mul_assoc,powerAdd,show a+2+(-1)=a+1 by ring] at h2
      exact (add_le_add h1 h2).trans_eq (by ring)
    -- Keep the two summands separate until after division by r.
    rw [show -au-1/w = (-(ru+1/2)-(r-w/2)/w)*r⁻¹ by
      dsimp [au]
      field_simp
      ring,abs_mul,abs_inv,abs_of_pos hr]
    calc
      _ ≤ ((A+A)*w^(a+1))*(A*w^(-1 : ℝ)) :=
        mul_le_mul hN hR hRv (by positivity)
      _ = (2*A^2)*w^a := by
        calc
          _ = (2*A^2)*(w^(a+1)*w^(-1 : ℝ)) := by ring
          _ = _ := by rw [powerAdd,show a+1+(-1)=a by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (powerOrder (by linarith)) (by positivity)
  have hA45 : A^4 ≤ A^5 := by
    convert mul_le_mul_of_nonneg_right hA (pow_nonneg hA0 4) using 1 <;> ring
  have hA25 := hA23.trans (hA34.trans hA45)
  have hA35 := hA34.trans hA45
  have hDrift : |-auE-1/w| ≤ C*w^(a-theta) := by
    rw [show -auE-1/w = (-au-1/w)-(auE-au) by ring]
    refine (abs_sub _ _).trans ((add_le_add hBasic hU).trans ?_)
    calc
      _ ≤ (2*A^2)*w^(a-theta)+(A^2+A^4)*1*w^(a-theta) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (show 0 ≤ A^2+A^4 by positivity))
          (Real.rpow_nonneg hw.le _))
      _ = (3*A^2+A^4)*w^(a-theta) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hAbsB : |bvE| ≤ A^3*S*w^(-1 : ℝ) := by
    dsimp [bvE]
    rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hrE,div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul hExp hV (abs_nonneg _) hA0) hRE hREv
      (by positivity)).trans_eq ?_
    ring
  have hB : |bvE-bv| ≤ (A^3+A^4)*|eps| *w^(-1-theta)*S := by
    have hRaw := (rr64c1_quotientCoefficients (ru := ru) (ruE := ruE) (rv := rv)
      (delta := delta) (mu := mu) hr hrE).2.1
    change |bvE-bv| ≤ _ at hRaw
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv] at hRaw
    refine hRaw.trans ?_
    calc
      _ = (|rv| *|Real.exp delta-1|)*rE⁻¹+|rv| *(|rE-r| *(r⁻¹*rE⁻¹)) := by ring
      _ ≤ ((A*S)*(A*|eps| *w^(-theta)))*(A*w^(-1 : ℝ))+
          (A*S)*(A^3*|eps| *w^(a-theta)) :=
        add_le_add (mul_le_mul (mul_le_mul hV hLog (abs_nonneg _) (by positivity))
          hRE hREv (by positivity)) (mul_le_mul hV hRerr (by positivity) (by positivity))
      _ = A^3*|eps| *S*(w^(-theta)*w^(-1 : ℝ))+
          A^4*|eps| *S*w^(a-theta) := by ring
      _ ≤ _ := by
        rw [powerAdd,show -theta+(-1) = -1-theta by ring]
        have h := mul_le_mul_of_nonneg_left
          (powerOrder (x := -1-theta) (y := a-theta) (by linarith only [haLower]))
          (show 0 ≤ A^4*|eps| *S by positivity)
        refine (add_le_add le_rfl h).trans_eq ?_
        ring
  have hCommonB : |mu⁻¹*bvE-bv| ≤ C*|eps| *(w^(-theta)+v^(-theta))*S*w^(-1 : ℝ) := by
    rw [show mu⁻¹*bvE-bv = bvE-bv+(mu⁻¹-1)*bvE by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ (A^3+A^4)*|eps| *w^(-1-theta)*S+
          (A*|eps| *v^(-theta))*(A^3*S*w^(-1 : ℝ)) :=
        add_le_add hB (mul_le_mul hMuDiff hAbsB (abs_nonneg _) (by positivity))
      _ = (A^3+A^4)*|eps| *(w^(-theta)*S*w^(-1 : ℝ))+
          A^4*|eps| *(v^(-theta)*S*w^(-1 : ℝ)) := by
        have h := powerAdd (-theta) (-1)
        rw [show -theta+(-1)=-1-theta by ring] at h
        rw [← h]
        ring
      _ ≤ _ := by
        have h1 : A^3+A^4 ≤ C := by dsimp [C]; linarith [pow_nonneg hA0 5]
        have h2 : A^4 ≤ C := by dsimp [C]; linarith [pow_nonneg hA0 5]
        convert add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg eps))
            (show 0 ≤ w^(-theta)*S*w^(-1 : ℝ) by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg eps))
            (show 0 ≤ v^(-theta)*S*w^(-1 : ℝ) by positivity)) using 1
        ring
  have hAbsU : |au| ≤ A^2*w^(-1 : ℝ) := by
    dsimp [au]
    rw [abs_div,abs_of_pos hr,div_eq_mul_inv]
    exact (mul_le_mul hRU hR hRv hA0).trans_eq (by ring)
  have hCommonU : |auE*mu⁻¹-au| ≤ C*|eps| *(w^(a-theta)+w^(-1 : ℝ)*v^(-theta)) := by
    rw [show auE*mu⁻¹-au = mu⁻¹*(auE-au)+au*(mu⁻¹-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ A*((A^2+A^4)*|eps| *w^(a-theta))+
          (A^2*w^(-1 : ℝ))*(A*|eps| *v^(-theta)) :=
        add_le_add (mul_le_mul hMu hU (abs_nonneg _) hA0)
          (mul_le_mul hAbsU hMuDiff (abs_nonneg _) (by positivity))
      _ = (A^3+A^5)*|eps| *w^(a-theta)+A^3*|eps| *(w^(-1 : ℝ)*v^(-theta)) := by ring
      _ ≤ _ := by
        have h1 : A^3+A^5 ≤ C := by dsimp [C]; linarith [pow_nonneg hA0 5]
        have h2 : A^3 ≤ C := by dsimp [C]; linarith [pow_nonneg hA0 5]
        convert add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg eps))
            (Real.rpow_nonneg hw.le _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg eps))
            (show 0 ≤ w^(-1 : ℝ)*v^(-theta) by positivity)) using 1
        ring
  refine ⟨hDrift,hAbsB.trans ?_,hB.trans ?_,hCommonB,hCommonU,hU.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [pow_nonneg hA0 5]) hS)
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [pow_nonneg hA0 5])
        (abs_nonneg eps)) (by positivity)) hS
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [pow_nonneg hA0 5]) (abs_nonneg eps)) (by positivity)

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.5).
The source forcing bounds preserve the exponent 2n-1 on the radius
majorant independently of the n-1 exponent on the scalar majorant.
The two equations use the outgoing quotients in their own charts. -/
theorem rr64c1_forcingWithRadiusWeight
    {a n theta w v y eps A B M au auE bv bvE mu p q P : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hv : 0 < v) (hy : 0 < y) (ha : -1 ≤ a)
    (he : eps ∈ Set.Icc (0 : ℝ) 1) (hA : 0 ≤ A) :
    let s := y^(2*n-1)+w^(a+2)
    let f := y^(n-1)*w^(-1/2 : ℝ)+w^(a+1)
    let omega := w^(-theta)+v^(-theta)
    |auE-au| ≤ A*eps*w^(a-theta) →
    |bvE-bv| ≤ A*eps*w^(-1-theta)*s →
    |auE*mu⁻¹-au| ≤ A*eps*(w^(a-theta)+w^(-1 : ℝ)*v^(-theta)) →
    |mu⁻¹*bvE-bv| ≤ A*eps*omega*s*w^(-1 : ℝ) →
    |auE*mu⁻¹| ≤ M*w^(-1 : ℝ) →
    |p| ≤ B*f → |q| ≤ B*w^(-1 : ℝ) →
    |-(1-eps)*((auE-au)*p+(bvE-bv)*q)| ≤
      A*B*eps*(w^(a-theta)*f+w^(-2-theta)*s) ∧
    |-auE*mu⁻¹*P-(1-eps)*((auE*mu⁻¹-au)*p+(mu⁻¹*bvE-bv)*q)| ≤
      M*w^(-1 : ℝ)*|P|+A*B*eps*omega*(w^(-1 : ℝ)*f+w^(-2 : ℝ)*s) := by
  intro s f omega hU hV hCommonU hCommonV hLead hP hQ
  have hE0 := he.1
  have hScale : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
    linarith [he.1]
  have hOmega : 0 ≤ omega := by dsimp [omega]; positivity
  have hS : 0 ≤ s := by dsimp [s]; positivity
  have hU' : |auE*mu⁻¹-au| ≤ A*eps*omega*w^(-1 : ℝ) := by
    have hW := Real.rpow_le_rpow_of_exponent_ge hw hw1
      (show -theta+(-1) ≤ a-theta by linarith only [ha])
    rw [Real.rpow_add hw] at hW
    refine hCommonU.trans ?_
    dsimp [omega]
    exact (mul_le_mul_of_nonneg_left (add_le_add hW le_rfl)
      (mul_nonneg hA he.1)).trans_eq (by ring)
  have hG : |(auE-au)*p+(bvE-bv)*q| ≤ A*B*eps*(w^(a-theta)*f+w^(-2-theta)*s) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (A*eps*w^(a-theta))*(B*f)+(A*eps*w^(-1-theta)*s)*(B*w^(-1 : ℝ)) :=
        add_le_add (mul_le_mul hU hP (abs_nonneg _) (by positivity))
          (mul_le_mul hV hQ (abs_nonneg _) (by positivity))
      _ = A*B*eps*(w^(a-theta)*f+(w^(-1-theta)*w^(-1 : ℝ))*s) := by ring
      _ = _ := by rw [← Real.rpow_add hw,show -1-theta+(-1) = -2-theta by ring]
  have hH : |(auE*mu⁻¹-au)*p+(mu⁻¹*bvE-bv)*q| ≤
      A*B*eps*omega*(w^(-1 : ℝ)*f+w^(-2 : ℝ)*s) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (A*eps*omega*w^(-1 : ℝ))*(B*f)+
          (A*eps*omega*s*w^(-1 : ℝ))*(B*w^(-1 : ℝ)) :=
        add_le_add (mul_le_mul hU' hP (abs_nonneg _) (by positivity))
          (mul_le_mul hCommonV hQ (abs_nonneg _) (by positivity))
      _ = A*B*eps*omega*(w^(-1 : ℝ)*f+(w^(-1 : ℝ)*w^(-1 : ℝ))*s) := by ring
      _ = _ := by rw [← Real.rpow_add hw]; norm_num
  constructor
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans
      (by simpa only [one_mul] using hG)
  · refine (abs_sub _ _).trans ?_
    rw [show -auE*mu⁻¹*P = -(auE*mu⁻¹)*P by ring,abs_mul (-(auE*mu⁻¹)),abs_neg,
      abs_mul (1-eps)]
    exact add_le_add (mul_le_mul_of_nonneg_right hLead (abs_nonneg _))
      ((mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans
        (by simpa only [one_mul] using hH))

end CriticalCollapse.RrChainE
