module

public import Mathlib
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets
public import CriticalCollapse.Proofs.SmallB151.RadiusBootstrap
public import CriticalCollapse.Proofs.ReadyC178.RadiusDerivInd

@[expose] public section

namespace CriticalCollapse.Mixed204

open Set CriticalCollapse.P52gData

/-- Graph node `P:auxiliary-solutions-vanishing-on-v-0` (`main-2026-12-04.tex` L.1969–1982,
Definition L.1951–1966). Setting: `n ≥ 4`, `k ≥ 2`, `Λ < 0`, `c² = Elem.b0c n ^ 2`,
`w = c²+1`, `α = Elem.b0alpha n`, `κ = κ_{Λ,n}`. The background `(Ω², r, φ)` is a `C^k`
solution on `[u_in,-ε] × [-S,0]` obeying, at `u = -ε`, the standing estimates `(r on C0-)`,
`(phi on C0-)`, `(Omega on C0-)` with constant `C_H`. The auxiliary solution
`(Ω²_aux, r_aux, φ_aux)` is a `C^k` solution on `[u_in,-ε] × [0,V₀]` with the characteristic
data `(data on V=0 ext)`, `(data phi on u=-epsilon ext)`, `(data lapse on u=-epsilon ext)` and
`(data r on u=-epsilon ext)`. In both, `r` is the (positive) area radius.
Conclusions: for every `u ∈ [u_in,-ε]`, `∂_V^i r_aux(u,0) = ∂_V^i r(u,0)` (`i ≤ k+1`),
`∂_V^j log Ω²_aux(u,0) = ∂_V^j log Ω²(u,0)`, `∂_V^j φ_aux(u,0) = ∂_V^j φ(u,0)` (`j ≤ k`); and on
`{(-ε,V)}`: `r_aux = ε/2 + O(ε^{c²+2})`, `∂_V r_aux = (κ/2) ε^{c²+2}(1 + O(ε^{2-α}))`,
`|∂_V^i r_aux| ≲ ε^{i(c²+1)+1}` (`i ≤ k+1`). The constants `C, U` depend only on
`(n, |Λ|, k, C_H)` and are independent of `ε`, `u_in`, `V₀`, `S` and the solutions. -/
theorem auxiliarySolutionsVanishingOnV0 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    {Λ C_H : ℝ} (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n ^ 2 + 1
    let κ := datarKappa n Λ
    let δ := 2 - Elem.b0alpha n
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → ε ≤ U → ∀ V₀ : ℝ, 0 < V₀ → V₀ ≤ 1 → ∀ S : ℝ, 0 < S →
      ∀ Ω2 r φ Ω2a ra φa : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
      (∀ p ∈ Icc uIn (-ε) ×ˢ Icc (-S) 0, 0 < r p) →
      |r (-ε, 0) - ε / 2| ≤ C_H * ε ^ (w + 1) →
      |derivWithin (fun V => r (-ε, V)) (Icc (-S) 0) 0 - (κ / 2) * ε ^ (w + 1)| ≤
        C_H * ε ^ (w + 1) * ε ^ δ →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε, V))) (Icc (-S) 0) 0| ≤
          C_H * ε ^ ((j : ℝ) * w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |iteratedDerivWithin j (fun V => φ (-ε, V)) (Icc (-S) 0) 0| ≤ C_H * ε ^ ((j : ℝ) * w)) →
      IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc 0 V₀) Ω2a ra φa →
      (∀ p ∈ Icc uIn (-ε) ×ˢ Icc 0 V₀, 0 < ra p) →
      (∀ u ∈ Icc uIn (-ε), ra (u, 0) = r (u, 0) ∧ Ω2a (u, 0) = Ω2 (u, 0) ∧ φa (u, 0) = φ (u, 0)) →
      EqOn (fun V => φa (-ε, V)) (Ode.taylorPoly k (fun j =>
        iteratedDerivWithin j (fun V => φ (-ε, V)) (Icc (-S) 0) 0)) (Icc 0 V₀) →
      EqOn (fun V => Real.log (Ω2a (-ε, V))) (Ode.taylorPoly k (fun j =>
        iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε, V))) (Icc (-S) 0) 0)) (Icc 0 V₀) →
      (∀ V ∈ Icc 0 V₀,
        derivWithin (derivWithin (fun V => ra (-ε, V)) (Icc 0 V₀)) (Icc 0 V₀) V =
          derivWithin (fun V => Real.log (Ω2a (-ε, V))) (Icc 0 V₀) V *
              derivWithin (fun V => ra (-ε, V)) (Icc 0 V₀) V -
            ra (-ε, V) * (derivWithin (fun V => φa (-ε, V)) (Icc 0 V₀) V) ^ 2) →
      derivWithin (fun V => ra (-ε, V)) (Icc 0 V₀) 0 =
        derivWithin (fun V => r (-ε, V)) (Icc (-S) 0) 0 →
      (∀ u ∈ Icc uIn (-ε),
        (∀ i ≤ k + 1, ((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[i] ra) (u, 0) =
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i] r) (u, 0)) ∧
        (∀ j ≤ k, ((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[j]
            (fun p => Real.log (Ω2a p))) (u, 0) =
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (Ω2 p))) (u, 0)) ∧
        (∀ j ≤ k, ((partialV (Icc uIn (-ε) ×ˢ Icc 0 V₀))^[j] φa) (u, 0) =
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u, 0))) ∧
      (∀ V ∈ Icc 0 V₀, |ra (-ε, V) - ε / 2| ≤ C * ε ^ (w + 1)) ∧
      (∀ V ∈ Icc 0 V₀, ∃ error : ℝ, |error| ≤ C * ε ^ δ ∧
        derivWithin (fun V => ra (-ε, V)) (Icc 0 V₀) V = (κ / 2) * ε ^ (w + 1) * (1 + error)) ∧
      (∀ i ≤ k + 1, ∀ V ∈ Icc 0 V₀,
        |iteratedDerivWithin i (fun V => ra (-ε, V)) (Icc 0 V₀) V| ≤
          C * ε ^ ((i : ℝ) * w + 1)) := by
  dsimp only
  obtain ⟨C1, U1, hC1, hU1, hU11, hboot⟩ :=
    SmallB151.auxiliarySolutions_radiusDataBootstrap n k hn hk hΛ hCH
  obtain ⟨C2, U2, hC2, hU2, hU21, hind⟩ :=
    ReadyC178.radiusDataDerivativeInduction_root n k hn hk hΛ hCH
  refine ⟨max C1 C2, min U1 U2, lt_max_of_lt_left hC1, lt_min hU1 hU2, ?_⟩
  intro uIn ε hε hεin hεU V₀ hV₀ hV₀1 S hS Ω2 r φ Ω2a ra φa hsol hrpos hH5 hH7 hHω hHφ
    hsola hrapos hV0 hTφ hTω hode hinit
  set w := Elem.b0c n ^ 2 + 1 with hw
  set J := Icc (0 : ℝ) V₀ with hJ
  set K := Icc (-S) (0 : ℝ) with hK
  have hab : uIn < -ε := by linarith
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, hV₀.le⟩
  have h0K : (0 : ℝ) ∈ K := ⟨by linarith, le_rfl⟩
  have hbI : -ε ∈ Icc uIn (-ε) := ⟨hab.le, le_rfl⟩
  have hJu : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hV₀
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by linarith)
  -- jets: instantiate the landed transport carrier
  let N : Bnc04b.AuxiliaryJetInterface k Λ :=
    { a := uIn, b := -ε, x0 := 0, J := J, K := K, ab := hab,
      ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
      nontrivJ := ⟨0, h0J, V₀, ⟨hV₀.le, le_rfl⟩, hV₀.ne⟩,
      nontrivK := ⟨0, h0K, -S, ⟨le_rfl, by linarith⟩, by linarith⟩,
      memJ := h0J, memK := h0K,
      left := ⟨Ω2a, ra, φa, hsola, hrapos⟩, right := ⟨Ω2, r, φ, hsol, hrpos⟩,
      lapse := fun u hu => (hV0 u hu).2.1, radius := fun u hu => (hV0 u hu).1,
      scalar := fun u hu => (hV0 u hu).2.2 }
  have hr1a : ContDiffOn ℝ 1 ra (Icc uIn (-ε) ×ˢ J) :=
    hsola.2.2.2.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have hr1 : ContDiffOn ℝ 1 r (Icc uIn (-ε) ×ˢ K) :=
    hsol.2.2.2.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have hinitR : partialV (Icc uIn (-ε) ×ˢ J) ra (-ε, 0) =
      partialV (Icc uIn (-ε) ×ˢ K) r (-ε, 0) := by
    have e1 := GGGou2.iterate_partialV_edge hJu hsola.2.1 hbI 1 hr1a 0 h0J
    have e2 := GGGou2.iterate_partialV_edge hKu hsol.2.1 hbI 1 hr1 0 h0K
    simp only [Function.iterate_one, iteratedDerivWithin_one] at e1 e2
    rw [e1, e2, hinit]
  have hjets := Bnc04b.auxiliarySolutionsVanishingOnV0_jetsAtUEpsAndTransport N rfl hTφ hTω hinitR
  -- the radius edge on u = -ε
  let d : EdgeCoefficients k ε w C_H :=
    { logLapse := fun j => iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε, V))) K 0,
      scalar := fun j => iteratedDerivWithin j (fun V => φ (-ε, V)) K 0,
      logLapse_bound := hHω, scalar_bound := hHφ }
  have hreg : ContDiffOn ℝ (k + 1) (fun V => ra (-ε, V)) J := by
    have hm : MapsTo (fun V : ℝ => ((-ε : ℝ), V)) J (Icc uIn (-ε) ×ˢ J) :=
      fun V hV => ⟨hbI, hV⟩
    exact_mod_cast hsola.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have htay : ∀ (c : ℕ → ℝ) (f : ℝ → ℝ), EqOn f (Ode.taylorPoly k c) J → ∀ V ∈ J,
      derivWithin f J V = deriv (Ode.taylorPoly k c) V := by
    intro c f hf V hV
    rw [derivWithin_congr hf (hf hV)]
    exact ((Ode.contDiff_taylorPoly k c).differentiable (by simp)).differentiableAt.derivWithin
      (hJu V hV)
  let e : RadiusEdge d V₀ :=
    { radius := fun V => ra (-ε, V), regular := hreg,
      equation := by
        intro V hV
        rw [hode V hV, htay _ _ hTω V hV, htay _ _ hTφ V hV]
        ring }
  have hr0 : e.radius 0 = r (-ε, 0) := (hV0 (-ε) hbI).1
  have hH5' : |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1) := by rw [hr0]; exact hH5
  have hH7' : |derivWithin e.radius (Icc 0 V₀) 0 - (datarKappa n Λ / 2) * ε ^ (w + 1)| ≤
      C_H * ε ^ (w + 1) * ε ^ (2 - Elem.b0alpha n) := by
    change |derivWithin (fun V => ra (-ε, V)) (Icc 0 V₀) 0 - _| ≤ _
    rw [hinit]; exact hH7
  have hεU1 : ε ≤ U1 := hεU.trans (min_le_left _ _)
  have hεU2 : ε ≤ U2 := hεU.trans (min_le_right _ _)
  have hlogd : ∀ j ≤ k, d.logLapse j =
      iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε, V))) (Icc (-S) 0) 0 := fun _ _ => rfl
  have hscd : ∀ j ≤ k, d.scalar j =
      iteratedDerivWithin j (fun V => φ (-ε, V)) (Icc (-S) 0) 0 := fun _ _ => rfl
  have hB := hboot ε hε hεU1 V₀ hV₀ hV₀1 d e hH5' hH7' S hS (Icc uIn (-ε)) Ω2 r φ hsol hbI
    hlogd hscd hr0 hinit
  have hI := hind ε hε hεU2 V₀ hV₀ hV₀1 d e hH5' hH7' S hS (Icc uIn (-ε)) Ω2 r φ hsol hbI
    hlogd hscd hr0 hinit
  have hCle1 : C1 ≤ max C1 C2 := le_max_left _ _
  have hCle2 : C2 ≤ max C1 C2 := le_max_right _ _
  refine ⟨hjets, ?_, ?_, ?_⟩
  · intro V hV
    exact (hB.2.2.2.1 V hV).trans (mul_le_mul_of_nonneg_right hCle1 (by positivity))
  · intro V hV
    obtain ⟨err, herr, heq⟩ := hB.2.2.2.2 V hV
    exact ⟨err, herr.trans (mul_le_mul_of_nonneg_right hCle1 (by positivity)), heq⟩
  · intro i hi V hV
    exact (hI i hi V hV).trans (mul_le_mul_of_nonneg_right hCle2 (by positivity))

end CriticalCollapse.Mixed204
