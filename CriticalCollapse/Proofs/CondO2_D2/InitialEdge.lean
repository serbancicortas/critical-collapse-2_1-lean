module

public import CriticalCollapse.Proofs.CondO2_D2.Chart
public import CriticalCollapse.Proofs.CondO2_D2.Transport

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 B0x287 Elem O2Chain

set_option autoImplicit false

/-- The identity holds on the entire closed first strip with both Bondi
expressions formed in their original solution domains. The equivalence
characterizes when the identity also holds with the perturbed domain as
the outer derivative domain. -/
theorem firstStrip_differenceTransport_commonDomain
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData DB (phiCenterLog (b0c n)) Ω r φ →
      ∀ ε ∈ Ioo 0 (min (1 / 16 : ℝ) (eps1 uIn)),
        let S := RrChainC.firstStrip (b0c n) Λ uIn ε
        ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
          ∀ p ∈ S, 0 < re p → 0 < partialV D re p →
            let Θ := bondiRadial DB r (bondiRadial DB r φ)
            let Θe := bondiRadial D re (bondiRadial D re φe)
            let Ψ := fun z => Θe z - (1 - ε) * Θ z
            let Pe := bondiSecondCoefficient Λ D Ωe re
            let Pb := bondiSecondCoefficient Λ DB Ω r
            let F := fun z => bondiSecondSource Λ D Ωe re φe z -
              (1 - ε) * bondiSecondSource Λ DB Ω r φ z
            let rhs := -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p
            partialU S Ψ p = rhs ∧
              (partialU D Ψ p = rhs ↔ DifferentiableWithinAt ℝ Ψ D p ∨ rhs = 0) := by
  obtain ⟨Ud, hUd, domains⟩ := characteristicDomains n hn Λ hΛ
  refine ⟨min Ud (1 / 2), lt_min hUd (by norm_num), ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb DB Ω r φ hBg hCenter ε he S D Ωe re φe hsub hSol
    p hp hr hv
  have huD : uIn ∈ Ico (-Ud) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have hu1 : -1 < uIn :=
    (show (-1 : ℝ) < -(1 / 2) by norm_num).trans_le
      ((neg_le_neg (min_le_right _ _)).trans huIn.1)
  have hs : uIn < uEps ε := ((bn01_between_iff huIn.2 hu1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have heD : ε ∈ Ioo 0 (min (1 / 2 : ℝ) (eps1 uIn)) := ⟨he.1,
    he.2.trans_le (min_le_min (by norm_num) le_rfl)⟩
  obtain ⟨hBgSol, hDomains⟩ := domains uIn huD V₀ hV₀ Ωb rb φb hBg hCenter
  obtain ⟨hpB, hpD, hrb, hvb⟩ := hDomains ε heD D hsub p hp
  have hSB : S ⊆ DB := fun q hq => (hDomains ε heD D hsub q hq).1.1
  have hUnique := stripUniqueDiff hn hΛ he.1 (he.2.le.trans (min_le_left _ _)) hs
  exact differenceTransport_commonDomain hBgSol hSol hpB hpD hUnique hp hSB hsub hrb hvb hr hv

/-- On the first strip after the initial incoming ray, the ambient derivative
in O2-D2 is the difference of the original-domain transport derivatives. -/
theorem firstStrip_differenceTransport
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData DB (phiCenterLog (b0c n)) Ω r φ →
      ∀ ε ∈ Ioo 0 (min (1 / 2 : ℝ) (eps1 uIn)),
        let S := RrChainC.firstStrip (b0c n) Λ uIn ε
        ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
          ∀ p ∈ S, uIn < p.1 → 0 < re p → 0 < partialV D re p →
            let Θ := bondiRadial DB r (bondiRadial DB r φ)
            let Θe := bondiRadial D re (bondiRadial D re φe)
            let Ψ := fun z => Θe z - (1 - ε) * Θ z
            let Pe := bondiSecondCoefficient Λ D Ωe re
            let Pb := bondiSecondCoefficient Λ DB Ω r
            let F := fun z => bondiSecondSource Λ D Ωe re φe z -
              (1 - ε) * bondiSecondSource Λ DB Ω r φ z
            partialU D Ψ p = -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p := by
  obtain ⟨U, hU, domains⟩ := characteristicDomains n hn Λ hΛ
  refine ⟨U, hU, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb DB Ω r φ hBg hCenter ε he S D Ωe re φe hsub hSol
    p hp hstart hr hv
  obtain ⟨hBgSol, hDomains⟩ := domains uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter
  obtain ⟨hpB, hpD, hrb, hvb⟩ := hDomains ε he D hsub p hp
  exact differenceTransport_of_nearby hBgSol hSol hpB hpD
    (background_mem_nhdsWithin hCenter hpB.1 hstart hrb D) hrb hvb hr hv

/-- At a negative background point, the background domain is a relative
neighborhood exactly when its exterior does not accumulate there. -/
theorem background_germ_iff {uIn : ℝ} {p : ℝ × ℝ} {D : Set (ℝ × ℝ)}
    (hp : p ∈ b0D uIn) :
    b0D uIn ∈ nhdsWithin p D ↔ p ∉ closure (D \ closure (b0D uIn)) := by
  have hClosed : IsClosed {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ q.2} :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_snd)
  have hSub : closure (b0D uIn) ⊆ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ q.2} :=
    closure_minimal (fun _ hq => ⟨hq.1, hq.2.1⟩) hClosed
  have hneg : {q : ℝ × ℝ | q.2 < 0} ∈ nhds p :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hp.2.2
  rw [← mem_compl_iff, ← interior_compl, mem_interior_iff_mem_nhds,
    mem_nhdsWithin_iff_eventually]
  constructor
  · intro h
    filter_upwards [h] with q hq
    exact fun hdiff => hdiff.2 (subset_closure (hq hdiff.1))
  · intro h
    filter_upwards [h, hneg] with q hq hqneg hqD
    have hc : q ∈ closure (b0D uIn) := by
      by_contra hext
      exact hq ⟨hqD, hext⟩
    exact ⟨(hSub hc).1, (hSub hc).2, hqneg⟩

/-- For a nonzero background trace the ambient identity is equivalent
to local containment of the perturbed domain or vanishing of the
transport expression. -/
theorem ambientTransport_iff_of_nonzeroTrace
    {uIn Λ ε : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ D Ωe re φe)
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn ∩ closure (interior (b0D uIn)))
    (hpe : p ∈ D ∩ closure (interior D))
    (hr : 0 < r p) (hv : 0 < partialV (b0D uIn) r p)
    (hre : 0 < re p) (hve : 0 < partialV D re p) (he : 1 - ε ≠ 0) :
    let DB := b0D uIn
    let Θ := bondiRadial DB r (bondiRadial DB r φ)
    let Θe := bondiRadial D re (bondiRadial D re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let Pe := bondiSecondCoefficient Λ D Ωe re
    let Pb := bondiSecondCoefficient Λ DB Ω r
    let F := fun z => bondiSecondSource Λ D Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ DB Ω r φ z
    let rhs := -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p
    Θ p ≠ 0 → (partialU D Ψ p = rhs ↔ DB ∈ nhdsWithin p D ∨ rhs = 0) := by
  intro DB Θ Θe Ψ Pe Pb F rhs hΘ
  classical
  by_cases hNear : DB ∈ nhdsWithin p D
  · have h : partialU D Ψ p = rhs :=
      differenceTransport_of_nearby hSol hSole hp hpe hNear hr hv hre hve
    simp [hNear, h]
  · have hexterior : p ∈ closure (D \ closure DB) := by
      by_contra h
      exact hNear ((background_germ_iff hp.1).mpr h)
    have hd := (secondTransportAt hSole hpe hre hve).1
    have hzero : partialU D Ψ p = 0 :=
      differenceDerivative_zero_at_exterior_edge he hexterior hd hΘ
    simp [hzero, hNear, eq_comm]

/-- If the perturbed domain contains a centre triangle with an earlier
initial time, exterior points accumulate at a later background initial edge. -/
theorem initialEdge_mem_closure_exterior
    {uEarlier uIn v : ℝ} {D : Set (ℝ × ℝ)}
    (hEarly : uEarlier < uIn) (hCenter : uIn ≤ v) (hv : v < 0)
    (hSub : b0D uEarlier ⊆ D) :
    (uIn,v) ∈ closure (D \ closure (b0D uIn)) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let d := min (δ / 2) ((uIn - uEarlier) / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd₁ : d ≤ δ / 2 := min_le_left _ _
  have hd₂ : d ≤ (uIn - uEarlier) / 2 := min_le_right _ _
  have hclosed : IsClosed {p : ℝ × ℝ | uIn ≤ p.1} := isClosed_le continuous_const continuous_fst
  have hCl : closure (b0D uIn) ⊆ {p : ℝ × ℝ | uIn ≤ p.1} :=
    closure_minimal (fun p hp => hp.1) hclosed
  refine ⟨(uIn - d, v), ⟨hSub ⟨by dsimp; linarith, by dsimp; linarith, hv⟩, ?_⟩, ?_⟩
  · intro hc
    have h := hCl hc
    change uIn ≤ uIn - d at h
    linarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
    constructor
    · have h : uIn - (uIn - d) = d := by ring
      rw [h, abs_of_pos hd]
      linarith
    · exact hδ

end CriticalCollapse.Cond.O2D2
