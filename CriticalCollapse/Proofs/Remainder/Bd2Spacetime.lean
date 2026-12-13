module

public import CriticalCollapse.Proofs.Remainder.ActualBondiChart
public import CriticalCollapse.Proofs.Remainder.ExteriorBondiDifferences
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA

/-- EXT-BD2, EXTE-CLOSE §§5.1–5.3: all six Bondi difference
families on the actual closed radial images, from physical source size,
first-order and second-order estimates. Both radii are evaluated at the
same outgoing label. All chart, jet and denominator steps are proved here;
the constant is fixed before endpoints, fields and epsilon. -/
theorem extBd2_from_physical_estimates {S DC DB DD Λ q α η : ℝ}
    (hS : 0 < S) (hDC : 0 ≤ DC) (hDB : 0 ≤ DB) (hDD : 0 ≤ DD)
    (hΛ : Λ ≤ 0) (hq : 0 ≤ q) (hα : α ≤ 2) (hη : 0 ≤ η) :
    ∃ KB > 0, ∀ a b W ε : ℝ,
      a < b → b < 0 → -1 ≤ a → W ∈ Ioc (0:ℝ) 1 → 0 ≤ ε →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ →
      IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) ΩE rE φE →
      let Q := exteriorRectangle a b W
      (∀ O R F : ℝ × ℝ → ℝ,
        (O,R,F) = (Ω,r,φ) ∨ (O,R,F) = (ΩE,rE,φE) → ∀ p ∈ Q,
        |p.1|/S ≤ R p ∧ |R p| ≤ S*|p.1| ∧
        |p.1|^(q+2)/S ≤ partialV Q R p ∧ |partialV Q R p| ≤ S*|p.1|^(q+2) ∧
        |partialV Q (partialV Q R) p| ≤ S*|p.1|^(2*(q+1)+1) ∧
        |O p| ≤ S*|p.1|^q ∧
        |partialV Q F p| ≤ S*|p.1|^(q+1) ∧
        |partialV Q (partialV Q F) p| ≤ S*|p.1|^(2*(q+1)) ∧
        |partialU Q F p| ≤ S/|p.1| ∧ |partialU Q R p| ≤ S) →
      (∀ p ∈ Q,
        |rE p-r p| ≤ DC*ε*|p.1|^(q+2-η) ∧
        |partialU Q rE p-partialU Q r p| ≤ DC*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ DC*ε*|p.1|^(1-α-η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ DC*ε*|p.1|^(q+1-η)) →
      (∀ p ∈ Q,
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ DB*ε*|p.1|^(q+1-η) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ DB*ε*|p.1|^(1-α-η) ∧
        |Real.log (ΩE p)-Real.log (Ω p)| ≤ DB*ε*|p.1|^(-η) ∧
        |partialV Q rE p-partialV Q r p| ≤ DB*ε*|p.1|^(q+2-η)) →
      (∀ p ∈ Q,
        |partialV Q (fun z => Real.log (ΩE z)) p-partialV Q (fun z => Real.log (Ω z)) p| ≤ DD*ε*|p.1|^(q+1-η) ∧
        |partialV Q (partialV Q rE) p-partialV Q (partialV Q r) p| ≤ DD*ε*|p.1|^(2*(q+1)+1-η) ∧
        |partialV Q (partialV Q φE) p-(1-ε)*partialV Q (partialV Q φ) p| ≤ DD*ε*|p.1|^(2*(q+1)-η)) →
      let I := Icc (0:ℝ) W
      ∀ u ∈ Icc a b,
        let R := fun v => r (u,v)
        let RE := fun v => rE (u,v)
        let J := Icc (R 0) (R W)
        let JE := Icc (RE 0) (RE W)
        let V := Function.invFunOn R I
        let VE := Function.invFunOn RE I
        let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
        let γE := fun ρ => Gt36.bondiGamma Q ΩE rE (u,VE ρ)
        let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
        let gE := fun ρ => Gt36.bondiGammabar Q rE (u,VE ρ)
        let Φ := fun ρ => φ (u,V ρ)
        let ΦE := fun ρ => φE (u,VE ρ)
        let N := fun ρ => partialU Q φ (u,V ρ)
        let NE := fun ρ => partialU Q φE (u,VE ρ)
        ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ v ∈ I,
          (∀ i ≤ 2,
            |iteratedDerivWithin i γE JE (RE v)-iteratedDerivWithin i γ J (R v)| ≤
              KB*ε*|u|^(-((i:ℝ)+2)-loss)) ∧
          |gE (RE v)-g (R v)| ≤ KB*ε*(|u|^(2-loss)+v*|u|^(q+1-loss)) ∧
          (∀ j ∈ Icc (1:ℕ) 2,
            |iteratedDerivWithin j gE JE (RE v)-iteratedDerivWithin j g J (R v)| ≤
              KB*ε*|u|^(-(j:ℝ)-loss)) ∧
          (∀ j ∈ Icc (1:ℕ) 2,
            |iteratedDerivWithin j ΦE JE (RE v)-(1-ε)*iteratedDerivWithin j Φ J (R v)| ≤
              KB*ε*|u|^(-(j:ℝ)-loss)) ∧
          |NE (RE v)-(1-ε)*N (R v)| ≤ KB*ε*|u|^(1-α-loss) ∧
          |derivWithin NE JE (RE v)-(1-ε)*derivWithin N J (R v)| ≤ KB*ε*|u|^(-2-loss) := by
  let C := 2*S
  have hC : 0 < C := by dsimp [C]; positivity
  have hSC : S ≤ C := by dsimp [C]; linarith
  have h2SC : 2*S ≤ C := le_rfl
  let M := 1+2*DC+DB+DD+S*DB
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hDCM : DC ≤ M := by dsimp [M]; nlinarith only [hDC,hDB,hDD,mul_nonneg hS.le hDB]
  have h2DCM : 2*DC ≤ M := by dsimp [M]; nlinarith only [hDB,hDD,mul_nonneg hS.le hDB]
  have hDBM : DB ≤ M := by dsimp [M]; nlinarith only [hDC,hDD,mul_nonneg hS.le hDB]
  have hDDM : DD ≤ M := by dsimp [M]; nlinarith only [hDC,hDB,mul_nonneg hS.le hDB]
  have hLM : S*DB ≤ M := by dsimp [M]; linarith
  obtain ⟨KB,hKB,HB⟩ := extBd2_slice_from_estimates (L := |Λ|) hC hM
  refine ⟨KB,hKB,?_⟩
  intro a b W ε hab hb ha hW hε Ω r φ ΩE rE φE hs he Q hSize hC1 hBoot hD2 I u hu
  dsimp only
  let R := fun v => r (u,v)
  let RE := fun v => rE (u,v)
  let J := Icc (R 0) (R W)
  let JE := Icc (RE 0) (RE W)
  let V := Function.invFunOn R I
  let VE := Function.invFunOn RE I
  let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
  let γE := fun ρ => Gt36.bondiGamma Q ΩE rE (u,VE ρ)
  let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
  let gE := fun ρ => Gt36.bondiGammabar Q rE (u,VE ρ)
  let Φ := fun ρ => φ (u,V ρ)
  let ΦE := fun ρ => φE (u,VE ρ)
  let N := fun ρ => partialU Q φ (u,V ρ)
  let NE := fun ρ => partialU Q φE (u,VE ρ)
  have hbg := hSize Ω r φ (Or.inl rfl)
  have hep := hSize ΩE rE φE (Or.inr rfl)
  have hp (v : ℝ) (hv : v ∈ I) : (u,v) ∈ Q := ⟨hu,hv⟩
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg (hu.2.trans_lt hb)]; linarith only [hu.1,ha]
  have positive {O A F : ℝ × ℝ → ℝ}
      (h : ∀ p ∈ Q, |p.1|/S ≤ A p ∧ |A p| ≤ S*|p.1| ∧
        |p.1|^(q+2)/S ≤ partialV Q A p ∧ |partialV Q A p| ≤ S*|p.1|^(q+2) ∧
        |partialV Q (partialV Q A) p| ≤ S*|p.1|^(2*(q+1)+1) ∧
        |O p| ≤ S*|p.1|^q ∧ |partialV Q F p| ≤ S*|p.1|^(q+1) ∧
        |partialV Q (partialV Q F) p| ≤ S*|p.1|^(2*(q+1)) ∧
        |partialU Q F p| ≤ S/|p.1| ∧ |partialU Q A p| ≤ S) :
      (∀ p ∈ Q, 0 < A p) ∧ (∀ p ∈ Q, 0 < partialV Q A p) := by
    constructor <;> intro p hp'
    · exact (div_pos (abs_pos.mpr (hp'.1.2.trans_lt hb).ne) hS).trans_le (h p hp').1
    · exact (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hp'.1.2.trans_lt hb).ne) _) hS).trans_le (h p hp').2.2.1
  obtain ⟨hpos,hvpos⟩ := positive hbg
  obtain ⟨hposE,hvposE⟩ := positive hep
  obtain ⟨hRW,hmap,hR,hΦ,hγ,hg,hpull,hval,heq⟩ :=
    exterior_bondi_chart hΛ a b W hab hW.1 Ω r φ hs hpos hvpos u hu
  obtain ⟨hREW,hmapE,hRE,hΦE,hγE,hgE,hpullE,hvalE,heqE⟩ :=
    exterior_bondi_chart hΛ a b W hab hW.1 ΩE rE φE he hposE hvposE u hu
  have val (v : ℝ) (hv : v ∈ I) :
      γ (R v) = Ω (u,v)/derivWithin R I v ∧
      g (R v) = -2*partialU Q r (u,v) ∧
      N (R v) = partialU Q φ (u,v) ∧
      derivWithin R I v = partialV Q r (u,v) ∧
      iteratedDerivWithin 2 R I v = ((partialV Q)^[2] r) (u,v) ∧
      derivWithin (fun v => φ (u,v)) I v = partialV Q φ (u,v) ∧
      iteratedDerivWithin 2 (fun v => φ (u,v)) I v = ((partialV Q)^[2] φ) (u,v) := hval v hv
  have valE (v : ℝ) (hv : v ∈ I) :
      γE (RE v) = ΩE (u,v)/derivWithin RE I v ∧
      gE (RE v) = -2*partialU Q rE (u,v) ∧
      NE (RE v) = partialU Q φE (u,v) ∧
      derivWithin RE I v = partialV Q rE (u,v) ∧
      iteratedDerivWithin 2 RE I v = ((partialV Q)^[2] rE) (u,v) ∧
      derivWithin (fun v => φE (u,v)) I v = partialV Q φE (u,v) ∧
      iteratedDerivWithin 2 (fun v => φE (u,v)) I v = ((partialV Q)^[2] φE) (u,v) := hvalE v hv
  let x := |u|
  let t := x^(q+1)
  let w := ε*x^(-η)
  have hx' : 0 < x := hx
  have hT : x^((q+1)*2) = t^2 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hx'.le (q+1) 2
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have ht1 : t ≤ 1 := Real.rpow_le_one hx.le hx1 (by linarith only [hq])
  have hεw : ε ≤ w := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (neg_nonpos.mpr hη)) hε
  have hw : 0 ≤ w := hε.trans hεw
  have hwt (e : ℝ) : ε*x^(e-η) = w*x^e := by
    dsimp only [w]
    rw [show e-η = -η+e by ring,Real.rpow_add hx]
    ring
  have hb1 : |u|^(q+2) = x*t := by
    dsimp only [t]
    rw [show q+2 = 1+(q+1) by ring,Real.rpow_add hx,Real.rpow_one]
  have hb2 : |u|^(2*(q+1)+1) = x*t^2 := by
    change x^(2*(q+1)+1) = x*t^2
    rw [show 2*(q+1)+1 = 1+(q+1)*2 by ring,Real.rpow_add hx',Real.rpow_one,hT]
  have ho : |u|^q = t/x := by
    change x^q = x^(q+1)/x
    rw [Real.rpow_add hx,Real.rpow_one]
    exact (mul_div_cancel_right₀ _ hx.ne').symm
  have hf2 : |u|^(2*(q+1)) = t^2 := by
    change x^(2*(q+1)) = t^2
    rw [mul_comm,hT]
  let scale : Fin 8 → ℝ := ![x,x*t,x*t^2,t/x,t,t^2,1/x,1]
  let y : ℝ → Fin 8 → ℝ := fun v =>
    ![R v,derivWithin R I v,iteratedDerivWithin 2 R I v,Ω (u,v),
      derivWithin (fun v => φ (u,v)) I v,iteratedDerivWithin 2 (fun v => φ (u,v)) I v,N (R v),g (R v)]
  let yE : ℝ → Fin 8 → ℝ := fun v =>
    ![RE v,derivWithin RE I v,iteratedDerivWithin 2 RE I v,ΩE (u,v),
      derivWithin (fun v => φE (u,v)) I v,iteratedDerivWithin 2 (fun v => φE (u,v)) I v,NE (RE v),gE (RE v)]
  have hysize : ∀ v ∈ I, (∀ i, |y v i| ≤ C*scale i) ∧ (∀ i, |yE v i| ≤ C*scale i) ∧
      scale 0/C ≤ y v 0 ∧ scale 1/C ≤ y v 1 ∧ scale 0/C ≤ yE v 0 ∧ scale 1/C ≤ yE v 1 := by
    intro v hv
    have hvv := val v hv
    have hvvE := valE v hv
    have hbs := hbg (u,v) (hp v hv)
    have hes := hep (u,v) (hp v hv)
    have widen {z z' : ℝ} (hz : |z| ≤ S*z') (hz' : 0 ≤ z') : |z| ≤ C*z' :=
      hz.trans (mul_le_mul_of_nonneg_right hSC hz')
    have inv : x/C ≤ x/S := div_le_div_of_nonneg_left hx.le hS hSC
    have invt : x*t/C ≤ x*t/S := div_le_div_of_nonneg_left (by positivity) hS hSC
    refine ⟨?_,?_,inv.trans hbs.1,?_,inv.trans hes.1,?_⟩
    · intro i
      fin_cases i <;> dsimp only [y,scale,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk]
      · exact widen hbs.2.1 hx.le
      · rw [hvv.2.2.2.1]
        exact widen (by simpa only [hb1] using hbs.2.2.2.1) (by positivity)
      · rw [hvv.2.2.2.2.1]
        exact widen (by simpa only [hb2,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using hbs.2.2.2.2.1) (by positivity)
      · exact widen (by simpa only [ho] using hbs.2.2.2.2.2.1) (by positivity)
      · rw [hvv.2.2.2.2.2.1]
        exact widen hbs.2.2.2.2.2.2.1 (by positivity)
      · rw [hvv.2.2.2.2.2.2]
        exact widen (by simpa only [x,hf2,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using hbs.2.2.2.2.2.2.2.1) (by positivity)
      · rw [hvv.2.2.1]
        simpa only [x,one_div,mul_one,one_mul,div_eq_mul_inv] using
          (div_le_div_of_nonneg_right hSC hx.le).trans' hbs.2.2.2.2.2.2.2.2.1
      · rw [hvv.2.1,abs_mul]
        norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have hh := mul_le_mul_of_nonneg_left hbs.2.2.2.2.2.2.2.2.2 (by norm_num : (0:ℝ) ≤ 2)
        simpa only [mul_one] using hh.trans h2SC
    · intro i
      fin_cases i <;> dsimp only [yE,scale,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk]
      · exact widen hes.2.1 hx.le
      · rw [hvvE.2.2.2.1]
        exact widen (by simpa only [hb1] using hes.2.2.2.1) (by positivity)
      · rw [hvvE.2.2.2.2.1]
        exact widen (by simpa only [hb2,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using hes.2.2.2.2.1) (by positivity)
      · exact widen (by simpa only [ho] using hes.2.2.2.2.2.1) (by positivity)
      · rw [hvvE.2.2.2.2.2.1]
        exact widen hes.2.2.2.2.2.2.1 (by positivity)
      · rw [hvvE.2.2.2.2.2.2]
        exact widen (by simpa only [x,hf2,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using hes.2.2.2.2.2.2.2.1) (by positivity)
      · rw [hvvE.2.2.1]
        simpa only [x,one_div,mul_one,one_mul,div_eq_mul_inv] using
          (div_le_div_of_nonneg_right hSC hx.le).trans' hes.2.2.2.2.2.2.2.2.1
      · rw [hvvE.2.1,abs_mul]
        norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have hh := mul_le_mul_of_nonneg_left hes.2.2.2.2.2.2.2.2.2 (by norm_num : (0:ℝ) ≤ 2)
        simpa only [mul_one] using hh.trans h2SC
    · rw [show scale 1 = x*t from rfl,show y v 1 = derivWithin R I v from rfl,hvv.2.2.2.1]
      exact invt.trans (by simpa only [hb1] using hbs.2.2.1)
    · rw [show scale 1 = x*t from rfl,show yE v 1 = derivWithin RE I v from rfl,hvvE.2.2.2.1]
      exact invt.trans (by simpa only [hb1] using hes.2.2.1)
  have hydiff : ∀ v ∈ I,
      |yE v 0-y v 0| ≤ M*w*x*t ∧
      |yE v 1-y v 1| ≤ M*w*x*t ∧
      |yE v 2-y v 2| ≤ M*w*x*t^2 ∧
      |yE v 3-y v 3| ≤ M*w*t/x ∧
      |yE v 4-(1-ε)*y v 4| ≤ M*w*t ∧
      |yE v 5-(1-ε)*y v 5| ≤ M*w*t^2 ∧
      |yE v 6-(1-ε)*y v 6| ≤ M*w*x^(1-α) ∧
      |yE v 7-y v 7| ≤ M*w*(x^2+v*t) := by
    intro v hv
    have hbs := hbg (u,v) (hp v hv)
    have hes := hep (u,v) (hp v hv)
    obtain ⟨hcR,hcU,hcN,hcF⟩ := hC1 (u,v) (hp v hv)
    obtain ⟨hbF,hbN,hbO,hbR⟩ := hBoot (u,v) (hp v hv)
    obtain ⟨hdO,hdR,hdF⟩ := hD2 (u,v) (hp v hv)
    have hvv := val v hv
    have hvvE := valE v hv
    have grow {z A e : ℝ} (hz : |z| ≤ A*ε*x^(e-η)) (hA : A ≤ M) : |z| ≤ M*w*x^e := by
      rw [mul_assoc,hwt e] at hz
      exact hz.trans (by
        convert mul_le_mul_of_nonneg_right hA (mul_nonneg hw (Real.rpow_nonneg hx.le e)) using 1 <;> ring)
    have hL := exterior_lapse_from_log hx hε hS.le hDB
      (hs.2.2.2.2.2.1 _ (hp v hv)) (he.2.2.2.2.2.1 _ (hp v hv))
      ((le_abs_self _).trans hbs.2.2.2.2.2.1)
      ((le_abs_self _).trans hes.2.2.2.2.2.1) hbO
    dsimp only [y,yE,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk]
    rw [hvv.2.2.2.1,hvvE.2.2.2.1,hvv.2.2.2.2.1,hvvE.2.2.2.2.1,
      hvv.2.2.2.2.2.1,hvvE.2.2.2.2.2.1,hvv.2.2.2.2.2.2,hvvE.2.2.2.2.2.2,
      hvv.2.2.1,hvvE.2.2.1,hvv.2.1,hvvE.2.1]
    refine ⟨?_,?_,?_,?_,grow hbF hDBM,?_,grow hcN hDCM,?_⟩
    · simpa only [x,hb1,mul_assoc] using grow hcR hDCM
    · simpa only [x,hb1,mul_assoc] using grow hbR hDBM
    · simpa only [x,hb2,mul_assoc,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using grow hdR hDDM
    · simpa only [x,ho,mul_div_assoc] using grow hL hLM
    · simpa only [x,hf2,Function.iterate_succ_apply',Function.iterate_zero,id_eq] using grow hdF hDDM
    · rw [show -2*partialU Q rE (u,v)-(-2*partialU Q r (u,v)) =
          -2*(partialU Q rE (u,v)-partialU Q r (u,v)) by ring,abs_mul]
      norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hh := mul_le_mul_of_nonneg_left hcU (by norm_num : (0:ℝ) ≤ 2)
      have hex : ε*(x^(2-η)+v*x^(q+1-η)) = w*(x^2+v*t) := by
        rw [mul_add, mul_left_comm ε v, hwt 2,hwt (q+1)]
        simp only [Real.rpow_two,t]
        ring
      rw [show 2*(DC*ε*(x^(2-η)+v*x^(q+1-η))) =
          (2*DC)*(ε*(x^(2-η)+v*x^(q+1-η))) by ring,hex] at hh
      exact hh.trans (by
        convert mul_le_mul_of_nonneg_right h2DCM
          (mul_nonneg hw (by have := hv.1; positivity : 0 ≤ x^2+v*t)) using 1 <;> ring)
  have H := HB x t α ε w hx hx1 ht ht1 hα hε hεw I J JE
    (uniqueDiffOn_Icc hW.1) (uniqueDiffOn_Icc hRW) (uniqueDiffOn_Icc hREW)
    (fun v hv => ⟨hv.1,hv.2.trans hW.2⟩)
    R (fun v => φ (u,v)) (fun v => Ω (u,v)) Φ γ g N
    RE (fun v => φE (u,v)) (fun v => ΩE (u,v)) ΦE γE gE NE
    hmap hmapE hR hRE hΦ hΦE hγ hγE hg hgE hpull hpullE
    (fun v hv => (hval v hv).1) (fun v hv => (hvalE v hv).1)
    (fun ρ hρ => (heq ρ hρ).1) (fun ρ hρ => (heqE ρ hρ).1)
    (fun ρ hρ => (heq ρ hρ).2.1) (fun ρ hρ => (heqE ρ hρ).2.1)
    (fun ρ hρ => (heq ρ hρ).2.2) (fun ρ hρ => (heqE ρ hρ).2.2) hysize hydiff
  intro loss hloss v hv
  have hηloss : η ≤ loss := by rcases hloss with rfl | rfl <;> linarith only [hη]
  have weaken (e : ℝ) : x^(e-η) ≤ x^(e-loss) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hηloss])
  have hpow (j : ℕ) : KB*w/x^j = KB*ε*x^(-(j:ℝ)-η) := by
    rw [show -(j:ℝ)-η = -η + -(j:ℝ) by ring,Real.rpow_add hx',
      Real.rpow_neg hx'.le,Real.rpow_neg hx'.le,Real.rpow_natCast]
    dsimp only [w]
    rw [Real.rpow_neg hx'.le]
    ring
  have lift {z : ℝ} {j : ℕ} (hz : |z| ≤ KB*w/x^j) : |z| ≤ KB*ε*x^(-(j:ℝ)-loss) := by
    rw [hpow] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (weaken _) (by positivity))
  obtain ⟨hγd,hgd,hgdd,hφd,hNd,hNdd⟩ := H v hv
  refine ⟨?_,?_,(fun j hj => lift (hgdd j hj)),(fun j hj => lift (hφd j hj)),?_,lift hNdd⟩
  · intro i hi
    convert lift (hγd i hi) using 1 <;> dsimp only [x] <;> push_cast <;> ring
  · have hex : ε*(x^(2-η)+v*x^(q+1-η)) = w*(x^2+v*t) := by
      rw [mul_add,mul_left_comm ε v,hwt 2,hwt (q+1)]
      simp only [Real.rpow_two,t]
      ring
    have heqg : KB*w*(x^2+v*t) = KB*ε*(x^(2-η)+v*x^(q+1-η)) := by
      calc
        _ = KB*(w*(x^2+v*t)) := by ring
        _ = _ := by rw [← hex]; ring
    rw [heqg] at hgd
    exact hgd.trans (mul_le_mul_of_nonneg_left
      (add_le_add (weaken 2) (mul_le_mul_of_nonneg_left (weaken (q+1)) hv.1))
      (mul_nonneg hKB.le hε))
  · have heqn : KB*w*x^(1-α) = KB*ε*x^(1-α-η) := by rw [mul_assoc,← hwt]; ring
    rw [heqn] at hNd
    exact hNd.trans (mul_le_mul_of_nonneg_left (weaken _) (by positivity))

end CriticalCollapse.Remainder
