module

public import CriticalCollapse.Proofs.BnChainB.ExactClosedChartJets
public import CriticalCollapse.Proofs.BnChainB.StripWeighted

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem DoubleNull

/-- Graph node BNCD-Z, H6 chart application (BNCD-CLOSE §3.3 Z₆).
The P66 first-order rows in their closed natural rectangle give the
zeroth- and first-order bounds in a common outgoing chart with the
BNC uniform C4 bounds. The lapse transfer includes the derivative
of the logarithmic Jacobian. -/
theorem bncdZ_compact_exterior_chart {a C P K εa : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hP : 0 < P) (hK : 1 ≤ K) (hεa : 0 < εa) :
    ∃ M ≥ (1 : ℝ), ∀ {Λ εb ε uIn w l h : ℝ},
      ε ∈ Icc εa εb → -1 < uIn → uIn < uEps ε → 0 < w → l < h →
      ∀ {x xi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      let I := Icc uIn (uEps ε)
      let J := Icc l h
      let W := Icc (0 : ℝ) w
      let D := I ×ˢ W
      let B := I ×ˢ J
      IsIncrDiffeoOn 4 x xi J W →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ J,
        |iteratedDerivWithin j x J z| ≤ K) →
      (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z) →
      (∀ p ∈ D, 0 < r p ∧ C⁻¹*|p.1|^(a+2) ≤ partialV D r p ∧
        partialV D r p ≤ C*|p.1|^(a+2) ∧ r p ≤ C*|p.1| ∧
        C⁻¹*|p.1|^a ≤ Ω p ∧ Ω p ≤ C*|p.1|^a ∧
        |partialV D φ p| ≤ P*|p.1|^(a+1) ∧
        |partialV D (fun z => Real.log (Ω z)) p| ≤ P*|p.1|^(a+1)) →
      let Ωξ := paperChartLapse J x Ω
      let rξ := paperChartField x r
      let φξ := paperChartField x φ
      ∀ p ∈ B, M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
        |partialV B rξ p|+|partialV B φξ p|+
          |partialV B (fun z => Real.log (Ωξ z)) p| ≤ M := by
  obtain ⟨L,hL,hLog⟩ := bncdCH_log_jacobian K hK
  let t₀ : ℝ := (2 : ℝ)^(-(1/εa))
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let M := max 1 (max (C*K/t₀^a) (max (C*K) (K*(C+2*P)+L)))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M,hM,?_⟩
  intro Λ εb ε uIn w l h hε huIn hu hw hlh x xi Ω r φ I J W D B hx hs hChart hLo hRows Ωξ rξ φξ
  have hB : paperChartDomain I J x D = B := by
    ext p
    exact ⟨fun hp => hp.1,fun hp => ⟨hp,hp.1,hx.mapsTo hp.2⟩⟩
  have hIn : I.Nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,uEps ε,⟨hu.le,le_rfl⟩,hu.ne⟩
  have hcl : D ⊆ closure (interior D) := by
    simp only [D,I,W,interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
      closure_interior_Icc hw.ne]
    exact Subset.rfl
  have hRep := bn05_chart_from_diffeo ordConnected_Icc hIn hx (Subset.refl D)
  have hSol := bn05_paper_representation hRep hs
  have hRowR := bncdCH_closed_chart_jet_identities (k := 1) (g := fun _ => 0)
    (by omega) hx (Subset.refl D) hcl hs.2.1 hSol.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.1.of_le (by norm_num))
    contDiffOn_const (F := rξ) (f := r) (fun p hp => by simp [rξ,paperChartField])
  have hRowP := bncdCH_closed_chart_jet_identities (k := 1) (g := fun _ => 0)
    (by omega) hx (Subset.refl D) hcl hs.2.1 hSol.2.1
    (hs.2.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num))
    contDiffOn_const (F := φξ) (f := φ) (fun p hp => by simp [φξ,paperChartField])
  have hRowL := bncdCH_closed_paper_lapse_identities ordConnected_Icc hIn hx
    (Subset.refl D) hcl hs
  rw [hB] at hRowR hRowP hRowL
  intro p hp
  let q := (p.1,x p.2)
  have hq : q ∈ D := ⟨hp.1,hx.mapsTo hp.2⟩
  have hT : |p.1| ∈ Icc t₀ 1 := (bncdH5_strip_u_range hεa hε huIn hp.1).2
  have hU₀ : 0 < |p.1| := ht₀.trans_le hT.1
  have hsmall (e : ℝ) (he : 0 ≤ e) : |p.1|^e ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hU₀.le hT.2 he
  obtain ⟨hr0,hrLo,hrHi,hr,hoLo,hoHi,hφ,hω⟩ := hRows q hq
  have hrV : |partialV D r q| ≤ C :=
    (abs_of_pos ((mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hU₀ _)).trans_le hrLo) ▸ hrHi).trans
      (mul_le_of_le_one_right hC.le (hsmall (a+2) (by positivity)))
  have hφV : |partialV D φ q| ≤ P :=
    hφ.trans (mul_le_of_le_one_right hP.le (hsmall (a+1) (by positivity)))
  have hωV : |partialV D (fun z => Real.log (Ω z)) q| ≤ P :=
    hω.trans (mul_le_of_le_one_right hP.le (hsmall (a+1) (by positivity)))
  have hJ₀ : 0 < derivWithin x J p.2 := (inv_pos.mpr hK₀).trans_le (hLo _ hp.2)
  have hJ₁ : derivWithin x J p.2 ≤ K := by
    simpa only [iteratedDerivWithin_one,abs_of_pos hJ₀] using hChart 1 le_rfl (by decide) _ hp.2
  have hMlow : C*K/t₀^a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMup : C*K ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMjet : K*(C+2*P)+L ≤ M := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hMin : M⁻¹ ≤ C⁻¹*t₀^a*K⁻¹ := by
    calc
      _ ≤ (C*K/t₀^a)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hM) (by positivity)).mpr hMlow
      _ = _ := by rw [inv_div]; ring
  have hOmini := mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht₀.le hT.1 ha) (inv_nonneg.mpr hC.le)) (hLo _ hp.2)
    (by positivity : 0 ≤ K⁻¹) (by positivity : 0 ≤ C⁻¹*|p.1|^a)
  have hOupper : Ω q ≤ C := hoHi.trans (mul_le_of_le_one_right hC.le (hsmall a ha))
  refine ⟨hMin.trans (hOmini.trans (mul_le_mul_of_nonneg_right hoLo hJ₀.le)),
    (mul_le_mul hOupper hJ₁ hJ₀.le hC.le).trans hMup,hr0.le,
    (hr.trans (mul_le_of_le_one_right hC.le hT.2)).trans
      ((le_mul_of_one_le_right hC.le hK).trans hMup),?_⟩
  have hR := (hRowR p hp).1 le_rfl
  have hF := (hRowP p hp).1 le_rfl
  have hG := (hRowL p hp).2.1
  simp only [iteratedDerivWithin_const,Nat.one_ne_zero,ite_false,add_zero] at hR hF
  have hJac := (hLog J (uniqueDiffOn_Icc hlh) x hx.contDiffOn hChart hLo).2 1 (by decide) p.2 hp.2
  have hωProd : |partialV D (fun z => Real.log (Ω z)) q * derivWithin x J p.2| ≤ P*K := by
    rw [abs_mul,abs_of_pos hJ₀]
    exact mul_le_mul hωV hJ₁ hJ₀.le hP.le
  rw [hR,hF,hG,abs_mul,abs_mul,abs_of_pos hJ₀]
  have hSum := add_le_add (add_le_add
    (mul_le_mul hrV hJ₁ hJ₀.le hC.le) (mul_le_mul hφV hJ₁ hJ₀.le hP.le))
    ((abs_add_le _ _).trans (add_le_add hωProd hJac))
  exact hSum.trans ((show C*K + P*K + (P*K + L) = K*(C+2*P)+L by ring).le.trans hMjet)

end CriticalCollapse.BnChainB
