module

public import CriticalCollapse.Proofs.NonColl.FirstStripBondiWeights

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

private structure Majorant where
  degree : ℕ
  crude : ℕ
  error : ℕ

private def Majorant.add (a b : Majorant) : Majorant :=
  ⟨max a.degree b.degree+1, max a.crude b.crude, max a.error b.error⟩

private def Majorant.mul (a b : Majorant) : Majorant :=
  ⟨a.degree+b.degree+1, a.crude+b.crude,
    min (max (a.error+b.crude) b.error) (max (b.error+a.crude) a.error)⟩

private def Fits (c w E x : ℝ) (a : Majorant) : Prop :=
  0 ≤ x ∧ x ≤ c^a.degree*w^a.crude ∧ x ≤ c^a.degree*(1+E*w^a.error)

private theorem fitConstant {c w E x : ℝ} {j : ℕ}
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hx : 0 ≤ x) (h : x ≤ c^j) :
    Fits c w E x ⟨j,0,0⟩ := by
  simp only [Fits,pow_zero,mul_one]
  exact ⟨hx,h,h.trans (le_mul_of_one_le_right (pow_nonneg hc _) (by linarith))⟩

private theorem fitAdd {c w E x y : ℝ} {a b : Majorant}
    (hc : 2 ≤ c) (hw : 1 ≤ w) (hE : 0 ≤ E)
    (hx : Fits c w E x a) (hy : Fits c w E y b) :
    Fits c w E (x+y) (a.add b) := by
  have hc₀ : 0 ≤ c := by linarith
  have hc₁ : 1 ≤ c := by linarith
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have bound {x y p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hx : x ≤ c^a.degree*p)
      {v : ℝ} (hv : 0 ≤ v) (hvq : v ≤ q) (hy : y ≤ c^b.degree*v) :
      x+y ≤ c^(max a.degree b.degree+1)*q := by
    have ha := mul_le_mul (pow_le_pow_right₀ hc₁ (le_max_left a.degree b.degree))
      hpq hp (pow_nonneg hc₀ _)
    have hb := mul_le_mul (pow_le_pow_right₀ hc₁ (le_max_right a.degree b.degree))
      hvq hv (pow_nonneg hc₀ _)
    calc
      _ ≤ c^(max a.degree b.degree)*q+c^(max a.degree b.degree)*q :=
        add_le_add (hx.trans ha) (hy.trans hb)
      _ = c^(max a.degree b.degree)*2*q := by ring
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (pow_nonneg hc₀ _))
          (hp.trans hpq)
  refine ⟨add_nonneg hx.1 hy.1,?_,?_⟩
  · exact bound (pow_nonneg hw₀ _) (pow_le_pow_right₀ hw (le_max_left _ _)) hx.2.1
      (pow_nonneg hw₀ _) (pow_le_pow_right₀ hw (le_max_right _ _)) hy.2.1
  · exact bound (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (le_max_left _ _)) hE) _)
      hx.2.2 (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (le_max_right _ _)) hE) _)
      hy.2.2

private theorem fitProductOneOrder {c w E x y : ℝ} {a b : Majorant}
    (hc : 2 ≤ c) (hw : 1 ≤ w) (hE : 0 ≤ E)
    (hx : Fits c w E x a) (hy : Fits c w E y b) :
    x*y ≤ c^(a.degree+b.degree+1)*(1+E*w^(max (a.error+b.crude) b.error)) := by
  obtain ⟨hx,_,hxe⟩ := hx
  obtain ⟨hy,hyc,hye⟩ := hy
  have hc₀ : 0 ≤ c := by linarith
  calc
    x*y ≤ (c^a.degree*(1+E*w^a.error))*y := mul_le_mul_of_nonneg_right hxe hy
    _ = c^a.degree*y+(c^a.degree*(E*w^a.error))*y := by ring
    _ ≤ c^a.degree*(c^b.degree*(1+E*w^b.error))+
        (c^a.degree*(E*w^a.error))*(c^b.degree*w^b.crude) :=
      add_le_add (mul_le_mul_of_nonneg_left hye (pow_nonneg hc₀ _))
        (mul_le_mul_of_nonneg_left hyc (by positivity))
    _ = c^(a.degree+b.degree)*(1+E*(w^b.error+w^(a.error+b.crude))) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      have H := add_le_add (pow_le_pow_right₀ hw (le_max_right (a.error+b.crude) b.error))
        (pow_le_pow_right₀ hw (le_max_left (a.error+b.crude) b.error))
      have hAux := mul_le_mul_of_nonneg_left H hE
      have hw₀ := zero_le_one.trans hw
      have hPos : 0 ≤ 1+E*w^(max (a.error+b.crude) b.error) := by positivity
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc₀ _)
      exact (show 1+E*(w^b.error+w^(a.error+b.crude)) ≤
        2*(1+E*w^(max (a.error+b.crude) b.error)) by linarith only [hAux]).trans
        (mul_le_mul_of_nonneg_right hc hPos)

private theorem fitMul {c w E x y : ℝ} {a b : Majorant}
    (hc : 2 ≤ c) (hw : 1 ≤ w) (hE : 0 ≤ E)
    (hx : Fits c w E x a) (hy : Fits c w E y b) :
    Fits c w E (x*y) (a.mul b) := by
  have hc₀ : 0 ≤ c := by linarith
  have hc₁ : 1 ≤ c := by linarith
  have hw₀ := zero_le_one.trans hw
  refine ⟨mul_nonneg hx.1 hy.1,?_,?_⟩
  · dsimp only [Majorant.mul]
    rw [pow_add w]
    calc
      x*y ≤ (c^a.degree*w^a.crude)*(c^b.degree*w^b.crude) :=
        mul_le_mul hx.2.1 hy.2.1 hy.1 (by positivity)
      _ = c^(a.degree+b.degree)*(w^a.crude*w^b.crude) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₁ (by omega)) (by positivity)
  · dsimp only [Majorant.mul]
    rcases le_total (max (a.error+b.crude) b.error) (max (b.error+a.crude) a.error) with h|h
    · rw [min_eq_left h]
      exact fitProductOneOrder hc hw hE hx hy
    · rw [min_eq_right h,mul_comm x y,add_comm a.degree b.degree]
      exact fitProductOneOrder hc hw hE hy hx

private theorem fitBound {c w E x : ℝ} {a : Majorant} {j d : ℕ}
    (hc : 1 ≤ c) (hw : 1 ≤ w) (hE : 0 ≤ E) (h : Fits c w E x a)
    (hj : a.error ≤ j) (hd : a.degree ≤ d) : x ≤ c^d*(1+E*w^j) := by
  refine h.2.2.trans (mul_le_mul (pow_le_pow_right₀ hc hd) ?_ ?_ (pow_nonneg (zero_le_one.trans hc) _))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hj) hE) _
  · have hw₀ := zero_le_one.trans hw
    positivity

/-- The Bondi transport polynomials preserve the half-power remainder with
loss at most twenty in the incoming variable. Here `w = |u|⁻¹`, and each
input and output is scaled by its leading incoming power. -/
theorem riiE1E_bondiTransportWeights {C : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ {w E ρ G H N b₁ b₂ b₃ Λ : ℝ},
      1 ≤ w → 0 ≤ E → E ≤ 1 →
      0 < ρ → ρ ≤ C → (2*ρ)⁻¹ ≤ C →
      0 ≤ G → G ≤ C → 0 ≤ H → H ≤ C → 0 ≤ N → N ≤ C →
      0 ≤ Λ → Λ ≤ C →
      0 ≤ b₁ → b₁ ≤ C*w^2 → b₁ ≤ C*(1+E*w^3) →
      0 ≤ b₂ → b₂ ≤ C*w^7 → b₂ ≤ C*(1+E*w^8) →
      0 ≤ b₃ → b₃ ≤ C*(1+E*w^13) →
      let G₁ := G*ρ*b₁^2
      let G₂ := G*(ρ^2*b₁^4+b₁^2+2*ρ*b₁*b₂)
      let G₃ := G*(ρ^3*b₁^6+3*ρ*b₁^4+6*ρ^2*b₁^3*b₂+
        4*b₁*b₂+2*ρ*b₂^2+2*ρ*b₁*b₃)
      let H₁ := Λ*ρ*G
      let H₂ := Λ*(G+ρ*G₁)
      let H₃ := Λ*(2*G₁+ρ*G₂)
      let M₁ := (H*b₁/2+N)/(2*ρ)
      let M₂ := ((H₁*b₁+H*b₂)/2+3*M₁)/(2*ρ)
      let M₃ := ((H₂*b₁+2*H₁*b₂+H*b₃)/2+5*M₂)/(2*ρ)
      G₁ ≤ K*(1+E*w^17) ∧ G₂ ≤ K*(1+E*w^16) ∧ G₃ ≤ K*(1+E*w^15) ∧
      H₁ ≤ K*(1+E*w^19) ∧ H₂ ≤ K*(1+E*w^18) ∧ H₃ ≤ K*(1+E*w^17) ∧
      M₁ ≤ K*(1+E*w^18) ∧ M₂ ≤ K*(1+E*w^17) ∧ M₃ ≤ K*(1+E*w^16) := by
  let c := max 2 C
  have hc : 2 ≤ c := le_max_left _ _
  have hcC : C ≤ c := le_max_right _ _
  have hc₀ : 0 ≤ c := by linarith
  have hc₁ : 1 ≤ c := by linarith
  let S : Majorant := ⟨1,0,0⟩
  let A : Majorant := ⟨1,2,3⟩
  let B : Majorant := ⟨1,7,8⟩
  let D : Majorant := ⟨2,13,13⟩
  let num : Majorant := ⟨3,0,0⟩
  let A₂ := A.mul A
  let A₃ := A₂.mul A
  let A₄ := A₂.mul A₂
  let A₆ := A₃.mul A₃
  let R₂ := S.mul S
  let R₃ := R₂.mul S
  let g₁ := (S.mul S).mul A₂
  let g₂ := S.mul (((R₂.mul A₄).add A₂).add ((num.mul S).mul A |>.mul B))
  let g₃ := S.mul ((((((R₃.mul A₆).add ((num.mul S).mul A₄)).add
    (((num.mul R₂).mul A₃).mul B)).add ((num.mul A).mul B)).add
    ((num.mul S).mul (B.mul B))).add (((num.mul S).mul A).mul D))
  let h₁ := (S.mul S).mul S
  let h₂ := S.mul (S.add (S.mul g₁))
  let h₃ := S.mul ((num.mul g₁).add (S.mul g₂))
  let m₁ := (((S.mul A).mul num).add S).mul S
  let m₂ := ((((h₁.mul A).add (S.mul B)).mul num).add
    (num.mul m₁)).mul S
  let m₃ := (((((h₂.mul A).add ((num.mul h₁).mul B)).add (S.mul D)).mul
    num).add (num.mul m₂)).mul S
  refine ⟨c^80,by positivity,?_⟩
  intro w E ρ G H N b₁ b₂ b₃ Λ hw hE hE₁ hρ hρC hρi hG hGC hH hHC hN hNC hΛ hΛC
    hb₁ hb₁c hb₁e hb₂ hb₂c hb₂e hb₃ hb₃e G₁ G₂ G₃ H₁ H₂ H₃ M₁ M₂ M₃
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have fitS {x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C) : Fits c w E x S := by
    apply fitConstant hc₀ hE hx
    simpa only [pow_one] using hxC.trans hcC
  have fitNum {x : ℝ} (hx : 0 ≤ x) (hx₆ : x ≤ 6) : Fits c w E x num :=
    fitConstant hc₀ hE hx (hx₆.trans ((by norm_num : (6:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num) hc 3)))
  have plus {x y : ℝ} {sx sy : Majorant}
      (hx : Fits c w E x sx) (hy : Fits c w E y sy) : Fits c w E (x+y) (sx.add sy) :=
    fitAdd hc hw hE hx hy
  have times {x y : ℝ} {sx sy : Majorant}
      (hx : Fits c w E x sx) (hy : Fits c w E y sy) : Fits c w E (x*y) (sx.mul sy) :=
    fitMul hc hw hE hx hy
  have fitR := fitS hρ.le hρC
  have fitRi := fitS (inv_nonneg.mpr (by positivity : 0 ≤ 2*ρ)) hρi
  have fitG := fitS hG hGC
  have fitH := fitS hH hHC
  have fitN := fitS hN hNC
  have fitΛ := fitS hΛ hΛC
  have fitA : Fits c w E b₁ A := by
    refine ⟨hb₁,?_,?_⟩
    · simpa only [A,pow_one] using hb₁c.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
    · simpa only [A,pow_one] using hb₁e.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
  have fitB : Fits c w E b₂ B := by
    refine ⟨hb₂,?_,?_⟩
    · simpa only [B,pow_one] using hb₂c.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
    · simpa only [B,pow_one] using hb₂e.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
  have fitD : Fits c w E b₃ D := by
    have hPow : 1 ≤ w^13 := one_le_pow₀ hw
    have hEw := mul_le_mul_of_nonneg_right hE₁ (pow_nonneg hw₀ 13)
    have h₁ := mul_le_mul_of_nonneg_left
      (show 1+E*w^13 ≤ 2*w^13 by linarith only [hPow,hEw]) hC.le
    have h₂ : 2*C ≤ c^2 := by
      rw [pow_two]
      exact mul_le_mul hc hcC hC.le hc₀
    refine ⟨hb₃,(hb₃e.trans h₁).trans ?_,hb₃e.trans
      (mul_le_mul_of_nonneg_right (hcC.trans ((pow_one c).symm.le.trans (pow_le_pow_right₀ hc₁ (by decide : (1:ℕ) ≤ 2)))) (by positivity))⟩
    rw [show C*(2*w^13) = (2*C)*w^13 by ring]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have fitA₂ : Fits c w E (b₁^2) A₂ := by simpa only [pow_two] using times fitA fitA
  have fitA₃ : Fits c w E (b₁^3) A₃ := by
    rw [show b₁^3 = b₁^2*b₁ by ring]
    exact times fitA₂ fitA
  have fitA₄ : Fits c w E (b₁^4) A₄ := by
    rw [show b₁^4 = b₁^2*b₁^2 by ring]
    exact times fitA₂ fitA₂
  have fitA₆ : Fits c w E (b₁^6) A₆ := by
    rw [show b₁^6 = b₁^3*b₁^3 by ring]
    exact times fitA₃ fitA₃
  have fitB₂ : Fits c w E (b₂^2) (B.mul B) := by simpa only [pow_two] using times fitB fitB
  have fitR₂ : Fits c w E (ρ^2) R₂ := by simpa only [pow_two] using times fitR fitR
  have fitR₃ : Fits c w E (ρ^3) R₃ := by
    rw [show ρ^3 = ρ^2*ρ by ring]
    exact times fitR₂ fitR
  have two := fitNum (x := 2) (by norm_num) (by norm_num)
  have three := fitNum (x := 3) (by norm_num) (by norm_num)
  have four := fitNum (x := 4) (by norm_num) (by norm_num)
  have five := fitNum (x := 5) (by norm_num) (by norm_num)
  have six := fitNum (x := 6) (by norm_num) (by norm_num)
  have half := fitNum (x := 1/2) (by norm_num) (by norm_num)
  have fitG₁ : Fits c w E G₁ g₁ := times (times fitG fitR) fitA₂
  have fitG₂ : Fits c w E G₂ g₂ := times fitG
    (plus (plus (times fitR₂ fitA₄) fitA₂) (times (times (times two fitR) fitA) fitB))
  have fitG₃ : Fits c w E G₃ g₃ := times fitG
    (plus (plus (plus (plus (plus (times fitR₃ fitA₆) (times (times three fitR) fitA₄))
      (times (times (times six fitR₂) fitA₃) fitB)) (times (times four fitA) fitB))
      (times (times two fitR) fitB₂)) (times (times (times two fitR) fitA) fitD))
  have fitH₁ : Fits c w E H₁ h₁ := times (times fitΛ fitR) fitG
  have fitH₂ : Fits c w E H₂ h₂ := times fitΛ (plus fitG (times fitR fitG₁))
  have fitH₃ : Fits c w E H₃ h₃ := times fitΛ (plus (times two fitG₁) (times fitR fitG₂))
  have fitM₁ : Fits c w E M₁ m₁ := by
    simpa only [M₁,m₁,div_eq_mul_inv,one_mul] using
      times (plus (times (times fitH fitA) half) fitN) fitRi
  have fitM₂ : Fits c w E M₂ m₂ := by
    simpa only [M₂,m₂,div_eq_mul_inv,one_mul] using
      times (plus (times (plus (times fitH₁ fitA) (times fitH fitB)) half)
        (times three fitM₁)) fitRi
  have fitM₃ : Fits c w E M₃ m₃ := by
    simpa only [M₃,m₃,div_eq_mul_inv,one_mul] using
      times (plus (times (plus (plus (times fitH₂ fitA) (times (times two fitH₁) fitB))
        (times fitH fitD)) half) (times five fitM₂)) fitRi
  exact ⟨fitBound hc₁ hw hE fitG₁ (j := 17) (by decide) (by decide),
    fitBound hc₁ hw hE fitG₂ (j := 16) (by decide) (by decide),
    fitBound hc₁ hw hE fitG₃ (j := 15) (by decide) (by decide),
    fitBound hc₁ hw hE fitH₁ (j := 19) (by decide) (by decide),
    fitBound hc₁ hw hE fitH₂ (j := 18) (by decide) (by decide),
    fitBound hc₁ hw hE fitH₃ (j := 17) (by decide) (by decide),
    fitBound hc₁ hw hE fitM₁ (j := 18) (by decide) (by decide),
    fitBound hc₁ hw hE fitM₂ (j := 17) (by decide) (by decide),
    fitBound hc₁ hw hE fitM₃ (j := 16) (by decide) (by decide)⟩

private theorem normalizeTwoTerm {U E : ℝ} (hU : 0 < U) (j k : ℕ) :
    U^j*(U^(-(j:ℝ))+E*U^(-((j+k:ℕ):ℝ))) = 1+E*(U⁻¹)^k := by
  rw [Real.rpow_neg hU.le,Real.rpow_neg hU.le,Real.rpow_natCast,Real.rpow_natCast,
    pow_add,inv_pow]
  field_simp

/-- Translate the normalized Bondi transport bounds back to the incoming
weights of RIIE1-E. The same constant works for all nine nonzero metric
and incoming-scalar readings. -/
theorem riiE1E_bondiUnscaledWeights {C : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ {U E ρ G H N b₁ b₂ b₃ Λ : ℝ},
      0 < U → U ≤ 1 → 0 ≤ E → E ≤ 1 →
      0 < ρ → ρ ≤ C*U → (2*(ρ/U))⁻¹ ≤ C →
      0 ≤ G → G ≤ C*U^(-2:ℝ) → 0 ≤ H → H ≤ C → 0 ≤ N → N ≤ C*U^(-1:ℝ) →
      0 ≤ Λ → Λ ≤ C →
      0 ≤ b₁ → b₁ ≤ C*U^(-3:ℝ) → b₁ ≤ C*(U^(-1:ℝ)+E*U^(-4:ℝ)) →
      0 ≤ b₂ → b₂ ≤ C*U^(-9:ℝ) → b₂ ≤ C*(U^(-2:ℝ)+E*U^(-10:ℝ)) →
      0 ≤ b₃ → b₃ ≤ C*(U^(-3:ℝ)+E*U^(-16:ℝ)) →
      let G₁ := G*ρ*b₁^2
      let G₂ := G*(ρ^2*b₁^4+b₁^2+2*ρ*b₁*b₂)
      let G₃ := G*(ρ^3*b₁^6+3*ρ*b₁^4+6*ρ^2*b₁^3*b₂+
        4*b₁*b₂+2*ρ*b₂^2+2*ρ*b₁*b₃)
      let H₁ := Λ*ρ*G
      let H₂ := Λ*(G+ρ*G₁)
      let H₃ := Λ*(2*G₁+ρ*G₂)
      let M₁ := (H*b₁/2+N)/(2*ρ)
      let M₂ := ((H₁*b₁+H*b₂)/2+3*M₁)/(2*ρ)
      let M₃ := ((H₂*b₁+2*H₁*b₂+H*b₃)/2+5*M₂)/(2*ρ)
      let F := E*U^(-20:ℝ)
      G₁ ≤ K*(U^(-3:ℝ)+F) ∧ G₂ ≤ K*(U^(-4:ℝ)+F) ∧ G₃ ≤ K*(U^(-5:ℝ)+F) ∧
      H₁ ≤ K*(U^(-1:ℝ)+F) ∧ H₂ ≤ K*(U^(-2:ℝ)+F) ∧ H₃ ≤ K*(U^(-3:ℝ)+F) ∧
      M₁ ≤ K*(U^(-2:ℝ)+F) ∧ M₂ ≤ K*(U^(-3:ℝ)+F) ∧ M₃ ≤ K*(U^(-4:ℝ)+F) := by
  obtain ⟨K,hK,h⟩ := riiE1E_bondiTransportWeights hC
  refine ⟨K,hK,?_⟩
  intro U E ρ G H N b₁ b₂ b₃ Λ hU hU₁ hE hE₁ hρ hρC hρi hG hGC hH hHC hN hNC hΛ hΛC
    hb₁ hb₁c hb₁e hb₂ hb₂c hb₂e hb₃ hb₃e G₁ G₂ G₃ H₁ H₂ H₃ M₁ M₂ M₃ F
  let w := U⁻¹
  have hw : 1 ≤ w := (one_le_inv₀ hU).mpr hU₁
  have scale {x : ℝ} (j k : ℕ)
      (hx : x ≤ C*(U^(-(j:ℝ))+E*U^(-((j+k:ℕ):ℝ)))) :
      U^j*x ≤ C*(1+E*w^k) := calc
    _ ≤ U^j*(C*(U^(-(j:ℝ))+E*U^(-((j+k:ℕ):ℝ)))) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg hU.le j)
    _ = _ := by rw [mul_left_comm,normalizeTwoTerm hU]
  have scaleCrude {x : ℝ} (j k : ℕ) (hx : x ≤ C*U^(-((j+k:ℕ):ℝ))) :
      U^j*x ≤ C*w^k := by
    apply (mul_le_mul_of_nonneg_left hx (pow_nonneg hU.le j)).trans_eq
    dsimp only [w]
    rw [Real.rpow_neg hU.le,Real.rpow_natCast,pow_add,inv_pow]
    field_simp
  have hG' : U^2*G ≤ C := by
    simpa only [pow_zero,mul_one] using scaleCrude 2 0 (by norm_num at hGC ⊢; exact hGC)
  have hN' : U*N ≤ C := by
    simpa only [pow_one,pow_zero,mul_one] using
      scaleCrude 1 0 (by norm_num at hNC ⊢; exact hNC)
  have hb₁c' : U*b₁ ≤ C*w^2 := by
    simpa only [pow_one] using scaleCrude 1 2 (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using hb₁c)
  have hb₂c' : U^2*b₂ ≤ C*w^7 := scaleCrude 2 7 (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using hb₂c)
  have hb₁e' : U*b₁ ≤ C*(1+E*w^3) := by
    simpa only [pow_one] using scale 1 3 (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using hb₁e)
  have hb₂e' : U^2*b₂ ≤ C*(1+E*w^8) := scale 2 8 (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using hb₂e)
  have hb₃e' : U^3*b₃ ≤ C*(1+E*w^13) := scale 3 13 (by simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using hb₃e)
  have hn := h hw hE hE₁ (div_pos hρ hU) ((div_le_iff₀ hU).mpr hρC) hρi
    (by positivity : 0 ≤ U^2*G) hG' hH hHC (by positivity : 0 ≤ U*N) hN' hΛ hΛC
    (by positivity : 0 ≤ U*b₁) hb₁c' hb₁e' (by positivity : 0 ≤ U^2*b₂) hb₂c' hb₂e'
    (by positivity : 0 ≤ U^3*b₃) hb₃e'
  obtain ⟨g₁,g₂,g₃,h₁,h₂,h₃,m₁,m₂,m₃⟩ := hn
  have lower {x : ℝ} (j k : ℕ) (hj : j+k = 20)
      (hx : U^j*x ≤ K*(1+E*w^k)) : x ≤ K*(U^(-(j:ℝ))+F) := by
    apply le_of_mul_le_mul_left ?_ (pow_pos hU j)
    rw [mul_left_comm, show F = E*U^(-((j+k:ℕ):ℝ)) by rw [hj]; rfl,normalizeTwoTerm hU]
    exact hx
  refine ⟨lower 3 17 rfl ?_,lower 4 16 rfl ?_,lower 5 15 rfl ?_,
    ?_,lower 2 18 rfl ?_,lower 3 17 rfl ?_,
    lower 2 18 rfl ?_,lower 3 17 rfl ?_,lower 4 16 rfl ?_⟩
  · convert g₁ using 1
    dsimp only [G₁]
    field_simp
  · convert g₂ using 1
    dsimp only [G₂]
    field_simp
  · convert g₃ using 1
    dsimp only [G₃]
    field_simp
  · have hx : U^1*H₁ ≤ K*(1+E*w^19) := by
      convert h₁ using 1
      dsimp only [H₁]
      field_simp
    simpa only [Nat.cast_one] using lower 1 19 rfl hx
  · convert h₂ using 1
    dsimp only [H₂,G₁]
    field_simp
  · convert h₃ using 1
    dsimp only [H₃,G₁,G₂]
    field_simp
  · convert m₁ using 1
    dsimp only [M₁]
    field_simp
  · convert m₂ using 1
    dsimp only [M₂,M₁,H₁]
    field_simp
  · convert m₃ using 1
    dsimp only [M₃,M₂,M₁,H₂,H₁,G₁]
    field_simp

end CriticalCollapse.Cond
