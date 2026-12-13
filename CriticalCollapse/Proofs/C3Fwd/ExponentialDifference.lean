module

public import CriticalCollapse.Proofs.Pa236.Exponential

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, D2 value step (P52-GAPS L198): the exponential
is Lipschitz with the maximum endpoint exponential as coefficient. -/
theorem p53gDpre_exp_value {a b M : ℝ}
    (ha : Real.exp a ≤ M) (hb : Real.exp b ≤ M) :
    |Real.exp a-Real.exp b| ≤ M*|a-b| := by
  have hab : ∀ z ∈ Icc (min a b) (max a b), ‖Real.exp z‖ ≤ M := by
    intro z hz
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_exp.mpr hz.2).trans
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left h] using ha
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z (_hz : z ∈ Icc (min a b) (max a b)) =>
      (Real.hasDerivAt_exp z).hasDerivWithinAt) hab
    (convex_Icc (min a b) (max a b))
    (show a ∈ Icc (min a b) (max a b) from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show b ∈ Icc (min a b) (max a b) from ⟨min_le_right _ _,le_max_right _ _⟩)
  simpa only [Real.norm_eq_abs,abs_sub_comm (Real.exp b) (Real.exp a),abs_sub_comm b a] using hh

/-- Graph node P53G-DPRE, full D2 analytic step (P52-GAPS L198):
all exponential-jet differences retain the relative difference factor.
The coefficient precedes the interval, fields, scales and error, and every
derivative is within the source domain. This proves the finite-order
chain-rule estimate rather than assuming a Bell-polynomial bound. -/
theorem p53gDpre_exponential_jet_difference (n : ℕ) (C₀ L : ℝ)
    (hC₀ : 0 < C₀) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (J : Set ℝ), UniqueDiffOn ℝ J → ∀ f g : ℝ → ℝ,
      ContDiffOn ℝ n f J → ContDiffOn ℝ n g J →
      ∀ S t ρ : ℝ, 0 ≤ S → 0 ≤ t → 0 ≤ ρ →
      (∀ v ∈ J, Real.exp (f v) ≤ C₀*S) →
      (∀ v ∈ J, Real.exp (g v) ≤ C₀*S) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ v ∈ J,
        |iteratedDerivWithin j f J v| ≤ L*t^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ v ∈ J,
        |iteratedDerivWithin j g J v| ≤ L*t^j) →
      (∀ j ≤ n, ∀ v ∈ J, |iteratedDerivWithin j (f-g) J v| ≤ ρ*t^j) →
      ∀ j ≤ n, ∀ v ∈ J,
        |iteratedDerivWithin j (fun z => Real.exp (f z)-Real.exp (g z)) J v| ≤
          C*S*ρ*t^j := by
  induction n with
  | zero =>
    refine ⟨C₀,hC₀,?_⟩
    intro J hJ f g hf hg S t ρ hS ht hρ heF heG hjF hjG hd j hj v hv
    have hj0 : j=0 := by omega
    subst j
    have hval := p53gDpre_exp_value (heF v hv) (heG v hv)
    have herr := hd 0 le_rfl v hv
    simp only [iteratedDerivWithin_zero,Pi.sub_apply,pow_zero,mul_one] at herr ⊢
    exact hval.trans ((mul_le_mul_of_nonneg_left herr (mul_nonneg hC₀.le hS)).trans_eq (by ring))
  | succ n ih =>
    obtain ⟨A,hA,hprev⟩ := ih
    obtain ⟨B,hB,hExp⟩ := Pa236.p52gPa_exponential_jets n C₀ L hC₀ hL
    let N : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)
    let K : ℝ := N*(A*L+B)
    refine ⟨max A K,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
    intro J hJ f g hf hg S t ρ hS ht hρ heF heG hjF hjG hd j hj v hv
    have hfN : ContDiffOn ℝ n f J := hf.of_le (by exact_mod_cast (Nat.le_succ n))
    have hgN : ContDiffOn ℝ n g J := hg.of_le (by exact_mod_cast (Nat.le_succ n))
    have hdiff := hprev J hJ f g hfN hgN S t ρ hS ht hρ heF heG
      (fun j hj hjn => hjF j hj (by omega))
      (fun j hj hjn => hjG j hj (by omega)) (fun j hjn => hd j (by omega))
    by_cases hjn : j ≤ n
    · exact (hdiff j hjn v hv).trans (by gcongr; exact le_max_left _ _)
    have hjtop : j=n+1 := by omega
    subst j
    let E := fun z => Real.exp (f z)-Real.exp (g z)
    let A₁ := E * derivWithin f J
    let A₂ := (fun z => Real.exp (g z)) * derivWithin (f-g) J
    have hdf : ContDiffOn ℝ n (derivWithin f J) J := hf.derivWithin hJ (by norm_cast)
    have hdd : ContDiffOn ℝ n (derivWithin (f-g) J) J :=
      (hf.sub hg).derivWithin hJ (by norm_cast)
    have hder : EqOn (derivWithin E J) (A₁+A₂) J := by
      intro z hz
      have hF := (hf.differentiableOn (by exact_mod_cast (show n+1 ≠ 0 by omega)) z hz).hasDerivWithinAt
      have hG := (hg.differentiableOn (by exact_mod_cast (show n+1 ≠ 0 by omega)) z hz).hasDerivWithinAt
      have hh := (hF.exp.sub hG.exp).derivWithin (hJ z hz)
      change derivWithin (fun x => Real.exp (f x)-Real.exp (g x)) J z = _ at hh
      dsimp [E,A₁,A₂]
      rw [hh,(hF.sub hG).derivWithin (hJ z hz)]
      ring
    have hdF : ∀ a ≤ n, |iteratedDerivWithin a (derivWithin f J) J v| ≤ L*t*t^a := by
      intro a ha
      rw [← iteratedDerivWithin_succ']
      simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hjF (a+1) (by omega) (by omega) v hv
    have hdD : ∀ a ≤ n, |iteratedDerivWithin a (derivWithin (f-g) J) J v| ≤ ρ*t*t^a := by
      intro a ha
      rw [← iteratedDerivWithin_succ']
      simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd (a+1) (by omega) v hv
    have hE : ContDiffOn ℝ n E J := hfN.exp.sub hgN.exp
    have hp₁ := Pa236.p52gPa_product_bound hJ hv hE hdf ht
      (fun a ha => hdiff a ha v hv) hdF
    have hgExp := hExp J hJ g hgN S t hS ht heG
      (fun a ha han => hjG a ha (by omega))
    have hp₂ := Pa236.p52gPa_product_bound hJ hv hgN.exp hdd ht
      (fun a ha => hgExp a ha v hv) hdD
    have hA₁ : ContDiffOn ℝ n A₁ J := by simpa only [A₁,Pi.mul_def] using hE.mul hdf
    have hA₂ : ContDiffOn ℝ n A₂ J := by simpa only [A₂,Pi.mul_def] using hgN.exp.mul hdd
    have hsum := iteratedDerivWithin_add hv hJ (hA₁ v hv) (hA₂ v hv)
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hder hv]
    change |iteratedDerivWithin n (A₁+A₂) J v| ≤ _
    rw [hsum]
    calc
      _ ≤ |iteratedDerivWithin n A₁ J v|+|iteratedDerivWithin n A₂ J v| := abs_add_le _ _
      _ ≤ K*S*ρ*t^(n+1) := by
        dsimp [A₁,A₂] at *
        have hh := add_le_add hp₁ hp₂
        convert hh using 1
        dsimp [K,N]
        rw [pow_succ]
        ring
      _ ≤ max A K*S*ρ*t^(n+1) := by gcongr; exact le_max_right _ _

/-- Graph node P53G-DPRE, D2 with the literal source powers
(P52-GAPS L198): insert the lapse, log-jet and difference-bootstrap
scales in the all-order exponential estimate. The constant is chosen
before epsilon, V, x and all exponents. -/
theorem p53gDpre_lapse_difference_weights (n : ℕ) (C₀ L : ℝ)
    (hC₀ : 0 < C₀) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (J : Set ℝ), UniqueDiffOn ℝ J → ∀ f g : ℝ → ℝ,
      ContDiffOn ℝ n f J → ContDiffOn ℝ n g J →
      ∀ x ε V χ c w η : ℝ, 0 < x → 0 < ε → 0 ≤ V →
      (∀ v ∈ J, Real.exp (f v) ≤ C₀*x^c) →
      (∀ v ∈ J, Real.exp (g v) ≤ C₀*x^c) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ v ∈ J,
        |iteratedDerivWithin j f J v| ≤ L*x^((j:ℝ)*w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ v ∈ J,
        |iteratedDerivWithin j g J v| ≤ L*x^((j:ℝ)*w)) →
      (∀ j ≤ n, ∀ v ∈ J,
        |iteratedDerivWithin j (f-g) J v| ≤ ε^χ*V*x^((j:ℝ)*w+η)) →
      ∀ j ≤ n, ∀ v ∈ J,
        |iteratedDerivWithin j (fun z => Real.exp (f z)-Real.exp (g z)) J v| ≤
          C*ε^χ*V*x^((j:ℝ)*w+c+η) := by
  obtain ⟨C,hC,hbound⟩ := p53gDpre_exponential_jet_difference n C₀ L hC₀ hL
  refine ⟨C,hC,?_⟩
  intro J hJ f g hf hg x ε V χ c w η hx hε hV hF hG hjF hjG hd j hj v hv
  have hpow (i : ℕ) : (x^w)^i=x^((i:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  have hh := hbound J hJ f g hf hg (x^c) (x^w) (ε^χ*V*x^η)
    (by positivity) (by positivity) (by positivity) hF hG
    (fun i hi hin z hz => by rw [hpow]; exact hjF i hi hin z hz)
    (fun i hi hin z hz => by rw [hpow]; exact hjG i hi hin z hz)
    (fun i hin z hz => by
      rw [hpow]
      convert hd i hin z hz using 1
      rw [Real.rpow_add hx]
      ring) j hj v hv
  rw [hpow] at hh
  convert hh using 1
  rw [Real.rpow_add hx,Real.rpow_add hx]
  ring

end CriticalCollapse.C3Fwd
