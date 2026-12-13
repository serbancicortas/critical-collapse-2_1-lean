module

public import CriticalCollapse.Proofs.P5a288.Induction

@[expose] public section
namespace CriticalCollapse.ExtOwnerB

/-- Graph nodes P5IMP-DA1–DA4, common numerical step
(P51-P52-IMPROVE L47–51,L228–240): the single SM51 threshold depends
only on the fixed coefficient and exponents, independently of both
auxiliary parameters and the outgoing width. -/
theorem difference_smallness (w χ η₁ η₂ η₃ η₄ C : ℝ)
    (hC : 0 ≤ C) (hχ : 0 < χ) (hη₃ : 0 < η₃)
    (hη₃₄ : η₃ < η₄) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < w-χ) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1/2 ∧
      ∀ x : ℝ, 0 < x → x ≤ U →
      C*(x^(2*(w-χ-η₄))+x^(η₄-η₃)+x^(w-χ-η₂)+
        x^(η₄-η₂)+x^(η₂-η₁)+x^w) ≤ 1/2 := by
  let d := min (2*(w-χ-η₄)) (min (η₄-η₃) (min (w-χ-η₂)
    (min (η₄-η₂) (min (η₂-η₁) w))))
  have hd : 0 < d := by
    dsimp [d]
    simp only [lt_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨U,hU,_hU1,hs⟩ := P52gData.datar_smallness hd
    (by norm_num : (0:ℝ) < 1/2) (6*C)
  refine ⟨min U (1/2),lt_min hU (by norm_num),min_le_right _ _,?_⟩
  intro x hx hxU
  have hx1 : x ≤ 1 := by linarith [hxU.trans (min_le_right U (1/2))]
  have h1 : d ≤ 2*(w-χ-η₄) := min_le_left _ _
  have h2 : d ≤ η₄-η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : d ≤ w-χ-η₂ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : d ≤ η₄-η₂ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : d ≤ η₂-η₁ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h6 : d ≤ w := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hp (t : ℝ) (ht : d ≤ t) : x^t ≤ x^d :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 ht
  calc
    _ ≤ C*(6*x^d) := mul_le_mul_of_nonneg_left
      (by linarith [hp _ h1,hp _ h2,hp _ h3,hp _ h4,hp _ h5,hp _ h6]) hC
    _ = (6*C)*x^d := by ring
    _ ≤ 1/2 := hs x hx (hxU.trans (min_le_left _ _))

/-- Graph nodes P5IMP-DA1/DA4, numerical step
(P51-P52-IMPROVE L194,L226): an improved weight gives the half
bootstrap bound through its exact exponent gap, including zero amplitude. -/
theorem weighted_gap_absorption {x U K A b d E : ℝ}
    (hx : 0 < x) (hxU : x ≤ U) (hK : 0 ≤ K) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hsmall : K*U^d ≤ 1/2) (hE : E ≤ K*A*x^(b+d)) :
    E ≤ (1/2:ℝ)*A*x^b := by
  have hs : K*x^d ≤ 1/2 := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxU hd) hK).trans hsmall
  calc
    E ≤ K*A*x^(b+d) := hE
    _ = (K*x^d)*(A*x^b) := by rw [Real.rpow_add hx]; ring
    _ ≤ (1/2:ℝ)*(A*x^b) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- Graph node P5IMP-DA4, numerical step (P51-P52-IMPROVE L194):
the gain is exactly 2(w-chi-eta4), with epsilon's weight unchanged. -/
theorem difference_a4_absorption {K ε χ V x U w η₄ E : ℝ} {i : ℕ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 < x) (hxU : x ≤ U)
    (hη₄ : η₄ ≤ w-χ) (hsmall : K*U^(2*(w-χ-η₄)) ≤ 1/2)
    (hE : E ≤ K*ε^(2*χ)*V^2*x^(2*((i:ℝ)+1)*w-2*χ)) :
    E ≤ (1/2:ℝ)*ε^(2*χ)*V^2*x^(2*(i:ℝ)*w+2*η₄) := by
  have hh := weighted_gap_absorption (E := E) (A := ε^(2*χ)*V^2)
    (b := 2*(i:ℝ)*w+2*η₄) hx hxU hK (by positivity)
    (by linarith : 0 ≤ 2*(w-χ-η₄)) hsmall
  have hh' := hh (by convert hE using 1; ring_nf)
  convert hh' using 1
  ring

/-- Graph node P5IMP-DA1, numerical step (P51-P52-IMPROVE L226):
reuse the proved radius absorption with the explicit epsilon amplitude. -/
theorem difference_a1_absorption {M ε χ V x w η₁ η₂ z : ℝ} {i : ℕ}
    (hε : 0 ≤ ε) (hx : 0 < x) (hV : 0 ≤ V)
    (hsmall : M*x^(η₂-η₁) ≤ 1/2)
    (hz : |z| ≤ M*ε^χ*V*x^(((i:ℝ)+1)*w+1+η₂)) :
    |z| ≤ (1/2:ℝ)*ε^χ*V*x^(((i:ℝ)+1)*w+1+η₁) := by
  have hh := P5a288.p5impA1_absorption (i := i) (w := w) hx
    (show 0 ≤ ε^χ*V by positivity) hsmall
    (by convert hz using 1; ring)
  convert hh using 1
  ring

/-- Graph node P5IMP-DA3, numerical step (source L2236–2237):
the printed single eta3 exponent gives exactly the gain eta4-eta3.
The second power is dominated using eta4<=w and U<=1. -/
theorem difference_a3_absorption {K ε χ V x U w η₃ η₄ E : ℝ} {i : ℕ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 < x) (hxU : x ≤ U) (hU : U ≤ 1)
    (hV : V ∈ Set.Icc 0 1) (hη₃₄ : η₃ ≤ η₄) (hη₄w : η₄ ≤ w)
    (hsmall : (2*K)*U^(η₄-η₃) ≤ 1/2)
    (hE : E ≤ K*ε^(2*χ)*V^(5/2:ℝ)*x^(2*(i:ℝ)*w+η₃)*(x^η₄+x^w)) :
    E ≤ (1/2:ℝ)*ε^(2*χ)*V^2*x^(2*(i:ℝ)*w+2*η₃) := by
  have hx1 : x ≤ 1 := hxU.trans hU
  have hvpow : V^(5/2:ℝ) ≤ V^2 := by
    by_cases hv0 : V = 0
    · subst V; norm_num
    · have hvp : 0 < V := lt_of_le_of_ne hV.1 (Ne.symm hv0)
      rw [← Real.rpow_natCast V 2]
      exact Real.rpow_le_rpow_of_exponent_ge hvp hV.2 (by norm_num)
  have hxp : x^w ≤ x^η₄ := Real.rpow_le_rpow_of_exponent_ge hx hx1 hη₄w
  have hb : E ≤ (2*K)*(ε^(2*χ)*V^2)*x^((2*(i:ℝ)*w+2*η₃)+(η₄-η₃)) := by
    calc
      E ≤ K*ε^(2*χ)*V^(5/2:ℝ)*x^(2*(i:ℝ)*w+η₃)*(x^η₄+x^w) := hE
      _ ≤ K*ε^(2*χ)*V^2*x^(2*(i:ℝ)*w+η₃)*(2*x^η₄) := by
        gcongr
        linarith
      _ = _ := by
        have he : x^((2*(i:ℝ)*w+2*η₃)+(η₄-η₃)) =
            x^(2*(i:ℝ)*w+η₃)*x^η₄ := by
          rw [← Real.rpow_add hx]
          congr 1
          ring
        rw [he]
        ring
  have hh := weighted_gap_absorption hx hxU (by positivity : 0 ≤ 2*K)
    (show 0 ≤ ε^(2*χ)*V^2 by positivity) (sub_nonneg.mpr hη₃₄) hsmall hb
  convert hh using 1
  ring

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap-setup,
numerical edge step (P51-P52-IMPROVE L169–171): a source W or A4
edge bound absorbs its epsilon exponent gap without division by V. -/
theorem edge_weight_absorption {C ε V b d χ z : ℝ}
    (hε : 0 < ε) (hV : 0 ≤ V) (hsmall : C*ε^d ≤ 1)
    (hz : |z| ≤ C*V*ε^(χ+b+d)) : |z| ≤ ε^χ*V*ε^b := by
  calc
    |z| ≤ C*V*ε^(χ+b+d) := hz
    _ = (C*ε^d)*(ε^χ*V*ε^b) := by
      rw [Real.rpow_add hε,Real.rpow_add hε]
      ring
    _ ≤ 1*(ε^χ*V*ε^b) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := one_mul _

/-- Graph nodes P5IMP-W and P5IMP-DA1, induction step
(P51-P52-IMPROVE L161–163,L225–226): reuse the proved finite weighted
triangular induction. The endpoint W radius weight corresponds to d=w+1;
the difference radius weight corresponds to d=1+eta2. This intermediate
does not assume the recurrence as a graph-node premise. -/
theorem radius_recurrence_bound (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x A w d : ℝ), 0 < x → 0 ≤ A →
      ∀ E : ℕ → ℝ,
      (∀ i ≤ k, E i ≤ C*(A*x^(((i:ℝ)+1)*w+d)+
        ∑ j ∈ Finset.range i, x^(((i-j:ℕ):ℝ)*w)*E j)) →
      ∀ i ≤ k, E i ≤ K*A*x^(((i:ℝ)+1)*w+d) :=
  P5a288.weighted_triangular_induction C hC k

/-- Graph node P5IMP-DA2, numerical edge step
(P51-P52-IMPROVE L210): compare the outgoing epsilon power with its
uniform u-weight, while retaining the explicit epsilon^chi factor. -/
theorem epsilon_weight_bound {ε x q χ : ℝ} (hε : 0 < ε)
    (hεx : ε ≤ x) (hq : χ ≤ q) : ε^q ≤ ε^χ*x^(q-χ) := by
  have he : ε^q = ε^χ*ε^(q-χ) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hε.le hεx (sub_nonneg.mpr hq)) (Real.rpow_nonneg hε.le _)

/-- Graph node P5IMP-DA2, numerical closing step (source L2244–2245):
the paper's three-term display absorbs through w-chi-eta2 and eta4-eta2.
This proves the weight bookkeeping without assuming the analytic display
as a graph-node hypothesis. -/
theorem difference_a2_absorption {C ε χ V x U w η₂ η₄ z : ℝ} {i : ℕ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hεx : ε ≤ x) (hx : 0 < x)
    (hxU : x ≤ U) (hU : U ≤ 1) (hV : V ∈ Set.Icc 0 1)
    (hw : 0 ≤ w) (hχ : 0 ≤ χ) (hη₂ : 0 ≤ η₂)
    (hgap : χ+η₂ ≤ w) (hη₂₄ : η₂ ≤ η₄)
    (hsmall : C*(2*U^(w-χ-η₂)+U^(η₄-η₂)) ≤ 1/2)
    (hz : |z| ≤ C*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*x^(((i:ℝ)+1)*w)+
      ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄))) :
    |z| ≤ (1/2:ℝ)*ε^χ*V*x^((i:ℝ)*w+η₂) := by
  let A := ε^χ*V*x^((i:ℝ)*w+η₂)
  have hV0 : 0 ≤ V := hV.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hx1 : x ≤ 1 := hxU.trans hU
  have hq : χ ≤ ((i:ℝ)+1)*w := by
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have hscale : x^(((i:ℝ)+1)*w-χ) =
      x^((i:ℝ)*w+η₂)*x^(w-χ-η₂) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have he : V*ε^(((i:ℝ)+1)*w) ≤ A*x^(w-χ-η₂) := by
    have hh := mul_le_mul_of_nonneg_left (epsilon_weight_bound hε hεx hq) hV.1
    rw [hscale] at hh
    convert hh using 1
    ring
  have h2 : ε^χ*V^2*x^(((i:ℝ)+1)*w) ≤ A*x^(w-χ-η₂) := by
    have hp : x^(((i:ℝ)+1)*w) ≤ x^(((i:ℝ)+1)*w-χ) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    have hv2 : V^2 ≤ V := by nlinarith [hV.1,hV.2]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hv2 (Real.rpow_nonneg hε.le χ))
      hp (Real.rpow_nonneg hx.le _) (by positivity : 0 ≤ ε^χ*V)
    rw [hscale] at hh
    convert hh using 1
    ring
  have h3 : ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄) ≤ A*x^(η₄-η₂) := by
    have hvp : V^(3/2:ℝ) ≤ V := by
      by_cases hv0 : V = 0
      · subst V; norm_num
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne hV.1 (Ne.symm hv0)) hV.2 (by norm_num : (1:ℝ) ≤ 3/2)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvp (Real.rpow_nonneg hε.le χ))
      (Real.rpow_nonneg hx.le ((i:ℝ)*w+η₄))
    have hs : x^((i:ℝ)*w+η₄) = x^((i:ℝ)*w+η₂)*x^(η₄-η₂) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [hs] at hh
    rw [hs]
    convert hh using 1
    ring
  have hs : C*(2*x^(w-χ-η₂)+x^(η₄-η₂)) ≤ 1/2 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxU (by linarith : 0 ≤ w-χ-η₂))
        (by norm_num : (0:ℝ) ≤ 2))
      (Real.rpow_le_rpow hx.le hxU (sub_nonneg.mpr hη₂₄))) hC
  calc
    |z| ≤ C*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*x^(((i:ℝ)+1)*w)+
        ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄)) := hz
    _ ≤ C*(A*x^(w-χ-η₂)+A*x^(w-χ-η₂)+A*x^(η₄-η₂)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add he h2) h3) hC
    _ = (C*(2*x^(w-χ-η₂)+x^(η₄-η₂)))*A := by ring
    _ ≤ (1/2:ℝ)*A := mul_le_mul_of_nonneg_right hs hA
    _ = _ := by dsimp [A]; ring

end CriticalCollapse.ExtOwnerB
