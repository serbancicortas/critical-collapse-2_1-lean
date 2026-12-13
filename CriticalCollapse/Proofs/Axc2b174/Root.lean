module

public import CriticalCollapse.Proofs.Axc2b167.LocalSystem

@[expose] public section

namespace CriticalCollapse.Axc2b174

open Set AxcLip AxcEU AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146 Axc2b167

/-- Graph node GT-CT-AXC2b as amended by
(GT-CENTRE-THEOREM L.781-806): for a C^3 radius with `r c = 0` and corner
slopes `-d_u r(c) = d_v r(c) = a > 0`, with `N = ‖r‖_{C^3}` and
`eta_2 = min H (a/(104(2N+1)))`, every `eta <= eta_2` gives the conclusion
in the node's order: (E-c), (E-d), (E-e) on `Q_eta \ {c}` (in `u,v`
orientation, `-d_x = d_u`, `d_y = d_v`, `a~ = -d_u r`, `b~ = d_v r`,
`Q_1 = d_v d_v phi`, `M = d_u d_v phi`, `P_1 = d_u d_u phi`); the two-step
operator `M -> Q_1 -> M` has norm `<= kappa_2 (1 + (104 N / a) eta)`, with
`kappa_2` the flat factor (so `208 N` at `a = 1/2`); the system `(M,Q_1)` has
a unique bounded (continuous) solution on `Q_eta \ {c}`, with `P_1` then
following from its integral form of (E-e). The scalar `phi`, the data `e`,
`U`, `Q` and the wave equation are the node's solution/edge-data hypotheses. -/
theorem gtCtAxc2b
    {uEdge H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hrU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hrV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 a (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      (∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p) →
      ∀ (e : Edges) (ηe E₀ PiBound G Λ corner : ℝ),
        HasEdgeData e ηe a a E₀ → η ≤ ηe →
        ∀ (U : Input η), InBall PiBound G U → (E₀+G)*η ≤ (1/50)*a →
        ∀ (Q : Field η), IsIFSystem e ηe Λ U Q →
        a*e.q₂ 0=a*e.p₁ 0 →
        ContDiffOn ℝ 1 e.p₁ (Icc 0 η) → ContDiffOn ℝ 1 e.q₂ (Icc 0 η) →
        let φ := fun p => AxcEU2.scalarPrimitive (cornerExtension U.p (e.p₁ 0))
          (cornerExtension Q (e.q₂ 0)) corner (axc2bFromNull uEdge p)
        ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η) →
        (∀ p ∈ bncPuncturedQuadrant uEdge η,
          2*r p*partialU (bncPuncturedQuadrant uEdge η)
            (partialV (bncPuncturedQuadrant uEdge η) φ) p +
          partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
          partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) →
        -- (E-c), (E-d), (E-e)
        (∀ p ∈ bncPuncturedQuadrant uEdge η,
          HasDerivWithinAt (fun v => (r (p.1,v))^(3/2:ℝ)*
              partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) (p.1,v))
            ((r p)^(1/2:ℝ)*(-partialU (bncPuncturedQuadrant uEdge η) r p*
              partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
              axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p)/2)
            (Icc uEdge (uEdge+η)) p.2 ∧
          HasDerivWithinAt (fun u => (r (u,p.2))^(1/2:ℝ)*
              partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) (u,p.2))
            ((r p)^(-(1/2):ℝ)*(-3*partialV (bncPuncturedQuadrant uEdge η) r p*
              partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
              axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p)/2)
            (Icc (uEdge-η) uEdge) p.1 ∧
          HasDerivWithinAt (fun v => (r (p.1,v))^(1/2:ℝ)*
              partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) (p.1,v))
            ((r p)^(-(1/2):ℝ)*(-3*partialU (bncPuncturedQuadrant uEdge η) r p*
              partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
              axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p)/2)
            (Icc uEdge (uEdge+η)) p.2) ∧
        -- operator norm of M -> Q_1 -> M
        (∃ g : CornerGeometry uEdge η r (a*(1-2*N*η/a)) (a*(1+2*N*η/a)),
          ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
            (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
            Ready141.gtCtAxc2bFlatFactor*(1+(104*N/a)*η)) ∧
        -- unique bounded (M,Q_1), then P_1
        ∃ M0 Q1 P1 eQ eP L1 L2 : QuadrantFields uEdge η,
          Continuous (fun p => M0 p) ∧ Continuous (fun p => Q1 p) ∧ Continuous (fun p => P1 p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            Q1 p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            P1 p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η, L1 p = axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η, L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η, uEdge < p.val.2 →
            eQ p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,p.val.2)) ∧
          (∀ p : bncPuncturedQuadrant uEdge η, p.val.1 < uEdge →
            eP p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) (p.val.1,uEdge)) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            M0 p = axc2bKernelIntegral uEdge η r true 3 1 Q1 p +
              edgeWeight uEdge r true 3 p*axc2bEdgeTrace true M0 p + axc2bSourceIntegral uEdge r true 3 L2 p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            Q1 p = axc2bKernelIntegral uEdge η r false 1 3 M0 p +
              edgeWeight uEdge r false 1 p*eQ p - axc2bSourceIntegral uEdge r false 1 L2 p) ∧
          (∀ p : bncPuncturedQuadrant uEdge η,
            P1 p = axc2bKernelIntegral uEdge η r true 1 3 M0 p +
              edgeWeight uEdge r true 1 p*eP p + axc2bSourceIntegral uEdge r true 1 L1 p) ∧
          ∀ Y : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
            Continuous (fun p => Y.1 p) → Continuous (fun p => Y.2.1 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.1 p = axc2bKernelIntegral uEdge η r true 3 1 Y.2.1 p +
                edgeWeight uEdge r true 3 p*axc2bEdgeTrace true M0 p + axc2bSourceIntegral uEdge r true 3 L2 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.2.1 p = axc2bKernelIntegral uEdge η r false 1 3 Y.1 p +
                edgeWeight uEdge r false 1 p*eQ p - axc2bSourceIntegral uEdge r false 1 L2 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.2.2 p = axc2bKernelIntegral uEdge η r true 1 3 Y.1 p +
                edgeWeight uEdge r true 1 p*eP p + axc2bSourceIntegral uEdge r true 1 L1 p) →
            Y = (M0,Q1,P1) := by
  intro N δ
  obtain ⟨hδ,hδH,hloc⟩ := gtCtAxc2b_original_data_local_system hH ha hr hr0 hrU hrV
  refine ⟨hδ,hδH,?_⟩
  intro η hη hηδ hpos e ηe E₀ PiBound G Λ corner he hηe U hU hgeo Q hIF hc hP hQ φ hφ hWave
  obtain ⟨g,hnorm,hrest⟩ := hloc η hη hηδ
  have hηH : η ≤ H := hηδ.trans hδH
  have hs : bncPuncturedQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1.1],hp.1.1.2⟩,⟨hp.1.2.1,by linarith [hp.1.2.2]⟩⟩
  have hr2 : ContDiffOn ℝ 2 r (bncPuncturedQuadrant uEdge η) :=
    (hr.mono hs).of_le (by norm_num)
  refine ⟨fun p hp => gtCtAxc2b_equations_punctured hη hr2 hφ hpos hWave hp,
    ⟨g,hnorm⟩,?_⟩
  exact hrest e ηe E₀ PiBound G Λ corner he hηe U hU hgeo Q hIF hc hP hQ hφ hWave

end CriticalCollapse.Axc2b174
