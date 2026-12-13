module

public import CriticalCollapse.Proofs.AxcEU.CornerBounds
public import CriticalCollapse.Proofs.AxcEU.CornerExtension

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.333-L.337):
J1' suffices for both scalar fields of any bounded IF-solution in the
source ball to tend to their prescribed corner values. The proof applies
the landed two-step contraction on smaller quadrants, with no second
scalar derivatives or regularity premise. -/
theorem gtAxcExistence_cornerValues {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    HasCornerValue U.p (e.p₁ 0) ∧ HasCornerValue Q (e.q₂ 0) := by
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hE₀ : 0 < E₀ := by linarith [he.bound_one]
  let γ := slopeGamma a b
  let K := 1 + 3 * (1 + 2 * γ) ^ 2
  let C := 2 * (|e.p₁ 0| + |e.q₂ 0|) * (E₀ + G) / min a b
  have hm : 0 < min a b := lt_min he.a_pos he.b_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hboth : ∀ ε > 0, ∃ (θ : ℝ) (hθη : θ ≤ η), 0 < θ ∧
      ‖restrictField hθη U.p - constantField θ (e.p₁ 0)‖ < ε ∧
      ‖restrictField hθη Q - constantField θ (e.q₂ 0)‖ < ε := by
    intro ε hε
    let E := ε / (4 * K)
    have hE : 0 < E := by dsimp [E]; positivity
    have hp0 := (edge_p₁_continuous he) 0 ⟨le_rfl, he.eta_pos.le⟩
    have hq0 := (edge_q₂_continuous he) 0 ⟨le_rfl, he.eta_pos.le⟩
    rw [Metric.continuousWithinAt_iff] at hp0 hq0
    obtain ⟨δp, hδp, hp⟩ := hp0 E hE
    obtain ⟨δq, hδq, hq⟩ := hq0 E hE
    let θ := min η (min (δp / 2) (min (δq / 2) (ε / (4 * K * (C + 1)))))
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hθη : θ ≤ η := min_le_left _ _
    have hθp : θ ≤ δp / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hθq : θ ≤ δq / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθC : θ ≤ ε / (4 * K * (C + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hPedge : ∀ x ∈ Icc 0 θ, |e.p₁ x - e.p₁ 0| ≤ E := by
      intro x hx
      have hxe : x ∈ Icc 0 ηe := ⟨hx.1, hx.2.trans (hθη.trans hηe)⟩
      have hdist : dist x 0 < δp := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        linarith [hx.2, hθp]
      have hh : dist (e.p₁ x) (e.p₁ 0) < E := hp hxe hdist
      simpa only [Real.dist_eq] using hh.le
    have hQedge : ∀ y ∈ Icc 0 θ, |e.q₂ y - e.q₂ 0| ≤ E := by
      intro y hy
      have hye : y ∈ Icc 0 ηe := ⟨hy.1, hy.2.trans (hθη.trans hηe)⟩
      have hdist : dist y 0 < δq := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
        linarith [hy.2, hθq]
      have hh : dist (e.q₂ y) (e.q₂ 0) < E := hq hye hdist
      simpa only [Real.dist_eq] using hh.le
    have hgeoθ : (E₀ + G) * θ ≤ (1 / 50) * min a b :=
      (mul_le_mul_of_nonneg_left hθη (by positivity)).trans hgeo
    have hb := ifSystem_corner_norm_bound he hθ (hθη.trans hηe) (restrictInput hθη U)
      (restrictInput_inBall hθη hU) hgeoθ (restrictField hθη Q) (ifSystem_restrict hθη h)
      hE.le hc hPedge hQedge
    have hM : 2 * (|e.p₁ 0| + |e.q₂ 0|) * ((E₀ + G) * θ) / min a b = C * θ := by dsimp [C]; ring
    change ‖restrictField hθη U.p - constantField θ (e.p₁ 0)‖ ≤
        K * (E + 2 * (|e.p₁ 0| + |e.q₂ 0|) * ((E₀ + G) * θ) / min a b) ∧
      ‖restrictField hθη Q - constantField θ (e.q₂ 0)‖ ≤
        K * (E + 2 * (|e.p₁ 0| + |e.q₂ 0|) * ((E₀ + G) * θ) / min a b) at hb
    rw [hM] at hb
    have hcut := (le_div_iff₀ (by positivity : 0 < 4 * K * (C + 1))).mp hθC
    have hKE : K * E = ε / 4 := by dsimp [E]; field_simp
    have hsmall : K * (E + C * θ) < ε := by
      nlinarith [mul_nonneg hK.le hθ.le]
    exact ⟨θ, hθη, hθ, hb.1.trans_lt hsmall, hb.2.trans_lt hsmall⟩
  constructor
  · apply hasCornerValue_of_restrict_norm
    intro ε hε
    obtain ⟨θ, ht, hθ, hp, _⟩ := hboth ε hε
    exact ⟨θ, ht, hθ, hp⟩
  · apply hasCornerValue_of_restrict_norm
    intro ε hε
    obtain ⟨θ, ht, hθ, _, hq⟩ := hboth ε hε
    exact ⟨θ, ht, hθ, hq⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(c), L.295,L.337):
under the source corner condition J1', both scalar transport fields extend
continuously to the entire closed quadrant with the prescribed values. -/
theorem gtAxcExistence_cornerContinuous {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    ContinuousOn (cornerExtension U.p (e.p₁ 0)) (quadrant η) ∧
      ContinuousOn (cornerExtension Q (e.q₂ 0)) (quadrant η) := by
  have hh := gtAxcExistence_cornerValues he hη hηe U hU hgeo Q h hc
  exact ⟨cornerExtension_continuousOn U.p hh.1, cornerExtension_continuousOn Q hh.2⟩

end CriticalCollapse.AxcEU
