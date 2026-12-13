module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.PairedJetAlgebra

@[expose] public section

namespace CriticalCollapse.Cond

open Set

/-- Paired radial estimates in terms of the two inverse chart identities.
The same coefficient controls the first and second derivatives of both
fields and the first radial derivative of the incoming scalar. -/
theorem paired_bondi_jet_weights
    {P Q p₂ q₂ r u v w Y ε M D A : ℝ}
    (hp : P ∈ Icc (1/4:ℝ) (3/4)) (hq : Q ∈ Icc (1/4:ℝ) (3/4))
    (hr : 0 ≤ r) (hru : r ≤ u) (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hw : 0 ≤ w) (hY : 0 ≤ Y) (he : 0 ≤ ε) (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hs : u^2*w ≤ A)
    (hp₂ : |p₂| ≤ M/v)
    (hd₁ : |Q-P| ≤ D*ε*r^2*Y)
    (hd₂ : |q₂-p₂| ≤ D*ε*r*(u/v)*Y)
    {g₁ g₂ G₁ G₂ f₁ f₂ F₁ F₂ n₁ N₁ : ℝ}
    (hG₁ : |G₁| ≤ M*w/v) (hG₂ : |G₂| ≤ M*w/v^2)
    (hF₁ : |F₁| ≤ M/(Real.sqrt u*Real.sqrt v))
    (hF₂ : |F₂| ≤ M/(Real.sqrt u*Real.sqrt v*v))
    (hN₁ : |N₁| ≤ M/u^2*(u/v)^(1/2:ℝ))
    (hg₁ : |Q*G₁-P*g₁| ≤ D*ε*Y/v)
    (hg₂ : |(Q^2*G₂+q₂*G₁)-(P^2*g₂+p₂*g₁)| ≤ D*ε*Y/v^2)
    (hf₁ : |Q*F₁-P*f₁| ≤ D*ε*r^2*Y/(Real.sqrt u*Real.sqrt v))
    (hf₂ : |(Q^2*F₂+q₂*F₁)-(P^2*f₂+p₂*f₁)| ≤ D*ε*r*Y/v)
    (hn₁ : |Q*N₁-P*n₁| ≤ D*ε*r*Y/(Real.sqrt u*Real.sqrt v)) :
    let L := 1+M+D+D*M*(1+A)
    let C := 64*L+128*L^2
    |G₁-g₁| ≤ C*ε*Y/v ∧ |G₂-g₂| ≤ C*ε*Y/v^2 ∧
    |F₁-f₁| ≤ C*ε*r*Y*(u/v)^(1/2:ℝ) ∧
    |F₂-f₂| ≤ C*ε*r*Y*(u/v)^(1/2:ℝ)/v ∧
    |N₁-n₁| ≤ C*ε*Y*(u/v)^(1/2:ℝ) := by
  intro L C
  let X := u/v
  let W := Real.sqrt u*Real.sqrt v
  let H := X^(1/2:ℝ)
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hX : 1 ≤ X := (one_le_div hv).mpr hvu
  have hH : 1 ≤ H := Real.one_le_rpow hX (by norm_num)
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hHW : H = u/W := by
    dsimp only [H,X]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hu.le]
    dsimp [W]
    field_simp
    exact Real.sq_sqrt hu.le
  have hXW : X/W = H/v := by rw [hHW]; dsimp [X]; ring
  have hs₁ : r^2*w ≤ A := (by gcongr : r^2*w ≤ u^2*w).trans hs
  have hs₂ : r*u*w ≤ A := calc
    _ ≤ u*u*w := by gcongr
    _ = u^2*w := by ring
    _ ≤ _ := hs
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hML : M ≤ L := by dsimp [L]; linarith only [hD, show 0 ≤ D*M*(1+A) by positivity]
  have hDL : D ≤ L := by dsimp [L]; linarith only [hM, show 0 ≤ D*M*(1+A) by positivity]
  have hDML : D*M ≤ L := by dsimp [L]; nlinarith only [hD,hM,mul_nonneg (mul_nonneg hD hM) hA]
  have hDMAL : D*M*A ≤ L :=
    (by dsimp [L]; nlinarith only [hD,hM,mul_nonneg hD hM])
  have hp₂' : |p₂| ≤ L/v := hp₂.trans (div_le_div_of_nonneg_right hML hv.le)
  have hga₁ : |Q*G₁-P*g₁| ≤ L*ε*(Y/v) :=
    hg₁.trans (by rw [← mul_div_assoc]; gcongr)
  have hga₂ : |(Q^2*G₂+q₂*G₁)-(P^2*g₂+p₂*g₁)| ≤ L*ε*(Y/v)/v := by
    refine hg₂.trans ?_
    rw [show L*ε*(Y/v)/v = L*ε*Y/v^2 by ring]
    gcongr
  have hgP₁ : |Q-P| * |G₁| ≤ L*ε*(Y/v) := calc
    _ ≤ (D*ε*r^2*Y)*(M*w/v) := by gcongr
    _ = D*M*(r^2*w)*ε*(Y/v) := by ring
    _ ≤ D*M*A*ε*(Y/v) := by gcongr
    _ ≤ _ := by gcongr
  have hgP₂ : |Q-P| * |G₂| ≤ L*ε*(Y/v)/v := calc
    _ ≤ (D*ε*r^2*Y)*(M*w/v^2) := by gcongr
    _ = D*M*(r^2*w)*ε*(Y/v)/v := by ring
    _ ≤ D*M*A*ε*(Y/v)/v := by gcongr
    _ ≤ _ := by gcongr
  have hgR : |q₂-p₂| * |G₁| ≤ L*ε*(Y/v)/v := calc
    _ ≤ (D*ε*r*(u/v)*Y)*(M*w/v) := by gcongr
    _ = D*M*(r*u*w)*ε*(Y/v)/v := by ring
    _ ≤ D*M*A*ε*(Y/v)/v := by gcongr
    _ ≤ _ := by gcongr
  have bg := paired_radial_bounds hp hq he (div_nonneg hY hv.le) hv hL
    (a := P*g₁) (A := Q*G₁) (b := P^2*g₂+p₂*g₁) (B := Q^2*G₂+q₂*G₁)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hga₁ hga₂ hgP₁ hgP₂ hgR hp₂'
  let Z := r*Y*H
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hfA₁ : |Q*F₁-P*f₁| ≤ L*ε*Z := calc
    _ ≤ D*ε*r^2*Y/W := hf₁
    _ ≤ D*ε*(r*u)*Y/W := by rw [pow_two r]; gcongr
    _ = D*ε*Z := by dsimp [Z]; rw [hHW]; ring
    _ ≤ _ := by gcongr
  have hfA₂ : |(Q^2*F₂+q₂*F₁)-(P^2*f₂+p₂*f₁)| ≤ L*ε*Z/v := calc
    _ ≤ D*ε*r*Y/v := hf₂
    _ ≤ L*ε*r*Y/v := by gcongr
    _ ≤ L*ε*(r*Y*H)/v := by
      rw [show L*ε*(r*Y*H)/v = (L*ε*r*Y/v)*H by ring]
      exact le_mul_of_one_le_right (by positivity) hH
  have hfP₁ : |Q-P| * |F₁| ≤ L*ε*Z := calc
    _ ≤ (D*ε*r^2*Y)*(M/W) := by gcongr
    _ = D*M*ε*(r*r)*Y/W := by ring
    _ ≤ D*M*ε*(r*u)*Y/W := by gcongr
    _ = D*M*ε*Z := by dsimp [Z]; rw [hHW]; ring
    _ ≤ _ := by gcongr
  have hfP₂ : |Q-P| * |F₂| ≤ L*ε*Z/v := calc
    _ ≤ (D*ε*r^2*Y)*(M/(W*v)) := by gcongr
    _ = D*M*ε*(r*r)*Y/(W*v) := by ring
    _ ≤ D*M*ε*(r*u)*Y/(W*v) := by gcongr
    _ = D*M*ε*Z/v := by dsimp [Z]; rw [hHW]; ring
    _ ≤ _ := by gcongr
  have hfR : |q₂-p₂| * |F₁| ≤ L*ε*Z/v := calc
    _ ≤ (D*ε*r*(u/v)*Y)*(M/W) := by gcongr
    _ = D*M*ε*r*Y*(X/W) := by dsimp [X]; ring
    _ = D*M*ε*Z/v := by rw [hXW]; dsimp [Z]; ring
    _ ≤ _ := by gcongr
  have bf := paired_radial_bounds hp hq he hZ hv hL
    (a := P*f₁) (A := Q*F₁) (b := P^2*f₂+p₂*f₁) (B := Q^2*F₂+q₂*F₁)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hfA₁ hfA₂ hfP₁ hfP₂ hfR hp₂'
  have hnA : |Q*N₁-P*n₁| ≤ L*ε*Y*H := calc
    _ ≤ D*ε*r*Y/W := hn₁
    _ ≤ D*ε*u*Y/W := by gcongr
    _ = D*ε*Y*H := by rw [hHW]; ring
    _ ≤ _ := by gcongr
  have hnP : |Q-P| * |N₁| ≤ L*ε*Y*H := calc
    _ ≤ (D*ε*r^2*Y)*(M/u^2*H) := by gcongr
    _ ≤ (D*ε*u^2*Y)*(M/u^2*H) := by gcongr
    _ = D*M*ε*Y*H := by field_simp
    _ ≤ _ := by gcongr
  have bn := paired_radial_first_bound hp.1 (a := P*n₁) (A := Q*N₁) rfl rfl
  refine ⟨bg.1.trans_eq (by ring),bg.2.trans_eq (by ring),
    bf.1.trans_eq (by dsimp [Z,H,X]; ring), bf.2.trans_eq (by dsimp [Z,H,X]; ring),?_⟩
  calc
    _ ≤ 4*(|Q*N₁-P*n₁|+|Q-P| * |N₁|) := bn
    _ ≤ 4*(L*ε*Y*H+L*ε*Y*H) := by gcongr
    _ = (8*L)*ε*Y*H := by ring
    _ ≤ _ := by gcongr; dsimp [C]; nlinarith only [hL,sq_nonneg L]

/-- Paired gammabar estimates from the radial mixed-radius identities. -/
theorem paired_gammabar_weights
    {u v r R g G g₁ G₁ ε Y w K Λ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u) (hu₁ : u ≤ 1)
    (hr : 0 ≤ r) (hru : r ≤ u) (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (hwY : w ≤ Y)
    (hR : |R-r| ≤ K*ε*r^2*u)
    (hG : |G| ≤ K*w) (hG₁ : |G₁| ≤ K*w/v)
    (hd : |G-g| ≤ K*ε*Y) (hd₁ : |G₁-g₁| ≤ K*ε*Y/v) :
    let C := |Λ| * (2*K+K^2)
    |-Λ*(G*R)-(-Λ*(g*r))| ≤ C*ε*r*Y ∧
    |-Λ*(G₁*R+G)-(-Λ*(g₁*r+g))| ≤ C*ε*(u/v)*Y := by
  intro C
  have hY : 0 ≤ Y := hw.trans hwY
  have hrU : r*u ≤ 1 := by nlinarith only [hru,hu₁,hr,hu, mul_nonneg hr (sub_nonneg.mpr hu₁)]
  have hr₂ : r^2 ≤ 1 := by
    have hr₁ := hru.trans hu₁
    nlinarith only [sq_nonneg r, mul_nonneg hr (sub_nonneg.mpr hr₁),hr₁]
  have e₁ : -Λ*(G*R)-(-Λ*(g*r)) = -Λ*((G-g)*r+G*(R-r)) := by ring
  have e₂ : -Λ*(G₁*R+G)-(-Λ*(g₁*r+g)) =
      -Λ*((G₁-g₁)*r+G₁*(R-r)+(G-g)) := by ring
  have hx : 1 ≤ u/v := (one_le_div hv).mpr hvu
  have hcoef : |Λ| * (K+K^2) ≤ C := by dsimp [C]; gcongr; linarith
  refine ⟨?_,?_⟩
  · rw [e₁,abs_mul,abs_neg]
    calc
      _ ≤ |Λ| * (|G-g| * r+|G| * |R-r|) := by
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hr])) (abs_nonneg _)
      _ ≤ |Λ| * ((K*ε*Y)*r+(K*w)*(K*ε*r^2*u)) := by gcongr
      _ = |Λ| * (K*ε*r*Y+K^2*ε*r*w*(r*u)) := by ring
      _ ≤ |Λ| * (K*ε*r*Y+K^2*ε*r*Y*1) := by gcongr
      _ = (|Λ| * (K+K^2))*ε*r*Y := by ring
      _ ≤ _ := by gcongr
  · rw [e₂,abs_mul,abs_neg]
    calc
      _ ≤ |Λ| * (|G₁-g₁| * r+|G₁| * |R-r|+|G-g|) := by
        have h₁ := abs_add_le ((G₁-g₁)*r) (G₁*(R-r))
        have h₂ := abs_add_le ((G₁-g₁)*r+G₁*(R-r)) (G-g)
        simp only [abs_mul,abs_of_nonneg hr] at h₁
        exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (abs_nonneg _)
      _ ≤ |Λ| * ((K*ε*Y/v)*u+(K*w/v)*(K*ε*r^2*u)+K*ε*Y) := by gcongr
      _ = |Λ| * (K*ε*(u/v)*Y+K^2*ε*(u/v)*w*r^2+K*ε*Y) := by ring
      _ ≤ |Λ| * (K*ε*(u/v)*Y+K^2*ε*(u/v)*Y*1+K*ε*(u/v)*Y) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hlast : K*ε*Y ≤ K*ε*(u/v)*Y := by
          calc
            _ ≤ (K*ε*Y)*(u/v) := le_mul_of_one_le_right (by positivity) hx
            _ = _ := by ring
        exact add_le_add (add_le_add le_rfl (by gcongr)) hlast
      _ = _ := by dsimp [C]; ring

end CriticalCollapse.Cond
