module

public import CriticalCollapse.Proofs.Fb241.Convolution

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, top-radius algebra (P52-GAPS L239–243):
the complete commuted Raychaudhuri difference, including every triple
product, has scale rho*x*t^(n+2). Its coefficient is fixed before the
scales and both jet families. Here k=n+1; no top derivative of the radius
is used as an input. -/
theorem p53gDho_raychaudhuri_difference (n : ℕ) {C x t ρ Rtop : ℝ}
    (ld le rd re pd pe : ℕ → ℝ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hld : ∀ j ≤ n, |ld (j+1)| ≤ C*t*t^j)
    (hle : ∀ j ≤ n, |le (j+1)| ≤ C*t*t^j)
    (hldiff : ∀ j ≤ n, |ld (j+1)-le (j+1)| ≤ C*ρ*t*t^j)
    (hrd : ∀ j ≤ n+1, |rd j| ≤ C*x*t^j)
    (hre : ∀ j ≤ n+1, |re j| ≤ C*x*t^j)
    (hrdiff : ∀ j ≤ n+1, |rd j-re j| ≤ C*ρ*x*t^j)
    (hpd : ∀ j ≤ n, |pd (j+1)| ≤ C*t*t^j)
    (hpe : ∀ j ≤ n, |pe (j+1)| ≤ C*t*t^j)
    (hpdiff : ∀ j ≤ n, |pd (j+1)-pe (j+1)| ≤ C*ρ*t*t^j)
    (heq : Rtop =
      ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ld (j+1)*rd (n-j+1))-
       (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*le (j+1)*re (n-j+1)))-
      ((∑ a ∈ Finset.range (n+1), (n.choose a:ℝ)*rd a*
          (∑ b ∈ Finset.range (n-a+1), ((n-a).choose b:ℝ)*pd (b+1)*pd (n-a-b+1)))-
       (∑ a ∈ Finset.range (n+1), (n.choose a:ℝ)*re a*
          (∑ b ∈ Finset.range (n-a+1), ((n-a).choose b:ℝ)*pe (b+1)*pe (n-a-b+1))))) :
    |Rtop| ≤ ((2:ℝ)^(n+1)*(C^2+C*((2:ℝ)^(n+1)*C^2)))*ρ*x*t^(n+2) := by
  let A : ℝ := (2:ℝ)^(n+1)*C^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let sd := fun m => ∑ b ∈ Finset.range (m+1), (m.choose b:ℝ)*pd (b+1)*pd (m-b+1)
  let se := fun m => ∑ b ∈ Finset.range (m+1), (m.choose b:ℝ)*pe (b+1)*pe (m-b+1)
  have hinner (m : ℕ) (hm : m ≤ n) :
      |sd m| ≤ A*(t*t)*t^m ∧ |se m| ≤ A*(t*t)*t^m ∧
      |sd m-se m| ≤ A*ρ*(t*t)*t^m := by
    have hh := Fb241.p52gLr_convolution hC hC ht ht ht hρ
      (fun j => pd (j+1)) (fun j => pd (j+1))
      (fun j => pe (j+1)) (fun j => pe (j+1))
      (fun j hj => hpd j (hj.trans hm)) (fun j hj => hpd j (hj.trans hm))
      (fun j hj => hpe j (hj.trans hm)) (fun j hj => hpe j (hj.trans hm))
      (fun j hj => hpdiff j (hj.trans hm)) (fun j hj => hpdiff j (hj.trans hm))
    have hp₁ : (2:ℝ)^m ≤ (2:ℝ)^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp₂ : (2:ℝ)^(m+1) ≤ (2:ℝ)^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨hh.1.trans ?_,hh.2.1.trans ?_,hh.2.2.trans ?_⟩
    · dsimp [A]
      calc
        _ = (2:ℝ)^m*C^2*(t*t)*t^m := by ring
        _ ≤ _ := by gcongr
    · dsimp [A]
      calc
        _ = (2:ℝ)^m*C^2*(t*t)*t^m := by ring
        _ ≤ _ := by gcongr
    · dsimp [A]
      calc
        _ = (2:ℝ)^(m+1)*C^2*ρ*(t*t)*t^m := by ring
        _ ≤ _ := by gcongr
  have hfirst := Fb241.p52gLr_convolution hC hC ht (mul_nonneg hx ht) ht hρ
    (fun j => ld (j+1)) (fun j => rd (j+1))
    (fun j => le (j+1)) (fun j => re (j+1)) hld
    (fun j hj => by convert hrd (j+1) (by omega) using 1; ring)
    hle (fun j hj => by convert hre (j+1) (by omega) using 1; ring) hldiff
    (fun j hj => by convert hrdiff (j+1) (by omega) using 1; ring)
  have hsecond := Fb241.p52gLr_convolution hC hA hx (mul_nonneg ht ht) ht hρ
    rd sd re se (fun j hj => hrd j (by omega)) (fun j hj => (hinner j hj).1)
    (fun j hj => hre j (by omega)) (fun j hj => (hinner j hj).2.1)
    (fun j hj => hrdiff j (by omega)) (fun j hj => (hinner j hj).2.2)
  rw [heq]
  calc
    _ ≤ |(∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ld (j+1)*rd (n-j+1))-
           (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*le (j+1)*re (n-j+1))|+
         |(∑ a ∈ Finset.range (n+1), (n.choose a:ℝ)*rd a*sd (n-a))-
           (∑ a ∈ Finset.range (n+1), (n.choose a:ℝ)*re a*se (n-a))| := by
      exact abs_sub _ _
    _ ≤ (2:ℝ)^(n+1)*C*C*ρ*t*(x*t)*t^n+
         (2:ℝ)^(n+1)*C*A*ρ*x*(t*t)*t^n := add_le_add hfirst.2.2 hsecond.2.2
    _ = _ := by dsimp [A]; rw [pow_add]; ring

/-- Graph node P53G-DHO, within-domain commutation (P52-GAPS L239):
differentiate the Raychaudhuri identity n times with the full Leibniz
coefficients. The top radius jet is obtained from the equation, including
at the endpoints of a closed nondegenerate source interval. -/
theorem p53gDho_raychaudhuri_commutation {n : ℕ} {J : Set ℝ}
    {r l φ : ℝ → ℝ} {v : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hr : ContDiffOn ℝ (n+2:ℕ) r J)
    (hl : ContDiffOn ℝ (n+1:ℕ) l J)
    (hφ : ContDiffOn ℝ (n+1:ℕ) φ J)
    (heq : EqOn (iteratedDerivWithin 2 r J)
      ((derivWithin l J)*(derivWithin r J)-r*((derivWithin φ J)*(derivWithin φ J))) J) :
    iteratedDerivWithin (n+2) r J v =
      (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
        iteratedDerivWithin (j+1) l J v*iteratedDerivWithin (n-j+1) r J v)-
      (∑ a ∈ Finset.range (n+1), (n.choose a:ℝ)*iteratedDerivWithin a r J v*
        (∑ b ∈ Finset.range (n-a+1), ((n-a).choose b:ℝ)*
          iteratedDerivWithin (b+1) φ J v*iteratedDerivWithin (n-a-b+1) φ J v)) := by
  have hrN : ContDiffOn ℝ n r J := hr.of_le (by exact_mod_cast (show n ≤ n+2 by omega))
  have hrN₁ : ContDiffOn ℝ (n+1:ℕ) r J :=
    hr.of_le (by exact_mod_cast (show n+1 ≤ n+2 by omega))
  have hdr : ContDiffOn ℝ n (derivWithin r J) J := hrN₁.derivWithin hJ (by norm_cast)
  have hdl : ContDiffOn ℝ n (derivWithin l J) J := hl.derivWithin hJ (by norm_cast)
  have hdp : ContDiffOn ℝ n (derivWithin φ J) J := hφ.derivWithin hJ (by norm_cast)
  have hfirst : ContDiffOn ℝ n ((derivWithin l J)*(derivWithin r J)) J := by
    simpa only [Pi.mul_def] using hdl.mul hdr
  have hsquare : ContDiffOn ℝ n ((derivWithin φ J)*(derivWithin φ J)) J := by
    simpa only [Pi.mul_def] using hdp.mul hdp
  have hsecond : ContDiffOn ℝ n (r*((derivWithin φ J)*(derivWithin φ J))) J := by
    simpa only [Pi.mul_def] using hrN.mul hsquare
  have hshift : iteratedDerivWithin (n+2) r J =
      iteratedDerivWithin n (iteratedDerivWithin 2 r J) J := by
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_succ',
      iteratedDerivWithin_succ',iteratedDerivWithin_succ',iteratedDerivWithin_zero]
  rw [hshift,iteratedDerivWithin_congr heq hv,
    iteratedDerivWithin_sub hv hJ (hfirst v hv) (hsecond v hv),
    iteratedDerivWithin_mul hv hJ (hdl v hv) (hdr v hv),
    iteratedDerivWithin_mul hv hJ (hrN v hv) (hsquare v hv)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← iteratedDerivWithin_succ',← iteratedDerivWithin_succ']
  · apply Finset.sum_congr rfl
    intro a ha
    have han : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hpa : ContDiffOn ℝ (n-a:ℕ) (derivWithin φ J) J :=
      hdp.of_le (by exact_mod_cast (Nat.sub_le n a))
    rw [iteratedDerivWithin_mul hv hJ (hpa v hv) (hpa v hv)]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    rw [← iteratedDerivWithin_succ',← iteratedDerivWithin_succ']

/-- Graph node P53G-DHO, complete within-interval top-radius estimate
(P52-GAPS L239–243): the original two Raychaudhuri equations and the
lower jet bounds give the actual highest radius-difference derivative.
Both commutation and all finite-product bounds are proved internally. -/
theorem p53gDho_radius_difference_within {n : ℕ} {J : Set ℝ}
    {rd re ld le pd pe : ℝ → ℝ} {v C x t ρ : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hrd : ContDiffOn ℝ (n+2:ℕ) rd J) (hre : ContDiffOn ℝ (n+2:ℕ) re J)
    (hld : ContDiffOn ℝ (n+1:ℕ) ld J) (hle : ContDiffOn ℝ (n+1:ℕ) le J)
    (hpd : ContDiffOn ℝ (n+1:ℕ) pd J) (hpe : ContDiffOn ℝ (n+1:ℕ) pe J)
    (hed : EqOn (iteratedDerivWithin 2 rd J)
      ((derivWithin ld J)*(derivWithin rd J)-rd*((derivWithin pd J)*(derivWithin pd J))) J)
    (hee : EqOn (iteratedDerivWithin 2 re J)
      ((derivWithin le J)*(derivWithin re J)-re*((derivWithin pe J)*(derivWithin pe J))) J)
    (hldB : ∀ j ≤ n, |iteratedDerivWithin (j+1) ld J v| ≤ C*t*t^j)
    (hleB : ∀ j ≤ n, |iteratedDerivWithin (j+1) le J v| ≤ C*t*t^j)
    (hlD : ∀ j ≤ n,
      |iteratedDerivWithin (j+1) ld J v-iteratedDerivWithin (j+1) le J v| ≤ C*ρ*t*t^j)
    (hrdB : ∀ j ≤ n+1, |iteratedDerivWithin j rd J v| ≤ C*x*t^j)
    (hreB : ∀ j ≤ n+1, |iteratedDerivWithin j re J v| ≤ C*x*t^j)
    (hrD : ∀ j ≤ n+1,
      |iteratedDerivWithin j rd J v-iteratedDerivWithin j re J v| ≤ C*ρ*x*t^j)
    (hpdB : ∀ j ≤ n, |iteratedDerivWithin (j+1) pd J v| ≤ C*t*t^j)
    (hpeB : ∀ j ≤ n, |iteratedDerivWithin (j+1) pe J v| ≤ C*t*t^j)
    (hpD : ∀ j ≤ n,
      |iteratedDerivWithin (j+1) pd J v-iteratedDerivWithin (j+1) pe J v| ≤ C*ρ*t*t^j) :
    |iteratedDerivWithin (n+2) (rd-re) J v| ≤
      ((2:ℝ)^(n+1)*(C^2+C*((2:ℝ)^(n+1)*C^2)))*ρ*x*t^(n+2) := by
  apply p53gDho_raychaudhuri_difference n
    (fun j => iteratedDerivWithin j ld J v) (fun j => iteratedDerivWithin j le J v)
    (fun j => iteratedDerivWithin j rd J v) (fun j => iteratedDerivWithin j re J v)
    (fun j => iteratedDerivWithin j pd J v) (fun j => iteratedDerivWithin j pe J v)
    hC hx ht hρ hldB hleB hlD hrdB hreB hrD hpdB hpeB hpD
  rw [iteratedDerivWithin_sub hv hJ (hrd v hv) (hre v hv),
    p53gDho_raychaudhuri_commutation hJ hv hrd hld hpd hed,
    p53gDho_raychaudhuri_commutation hJ hv hre hle hpe hee]
  ring

end CriticalCollapse.C3Fwd
