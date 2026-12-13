module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14

/-- Graph node BNC-05#compactness:
extract ONE subsequence of the actual three-field moving-polygon C3
sequence, with convergence of the full ordered finite C2 jet on EVERY
member of the actual exhaustion. No a priori value/derivative limit,
equicontinuity premise or common starting index is assumed. -/
theorem bnc05_moving_jet_compactness {a u X C : ℝ}
    (hu : a < u) (hX : u < X) (hC : 0 ≤ C)
    {un Xn : ℕ → ℝ} (hgeom : ∀ n, a < un n ∧ un n < Xn n)
    (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ}
    (hreg : ∀ n j, ContDiffOn ℝ 3 (f n j) (bnc04Domain a (un n) (Xn n)))
    (hbound : ∀ n j, JetDist 3 (bnc04Domain a (un n) (Xn n)) (f n j) (fun _ => 0) C) :
    ∃ (σ : ℕ → ℕ) (q : ℝ × ℝ → Fin 3 → Fin 7 → ℝ), StrictMono σ ∧
      (∀ m, ContinuousOn q (bnc05Exhaustion a u X m)) ∧
      ∀ m, TendstoUniformlyOn
        (fun n p j => bnc05Jet (bnc04Domain a (un (σ n)) (Xn (σ n))) (f (σ n) j) p)
        q atTop (bnc05Exhaustion a u X m) := by
  let D (n : ℕ) := bnc04Domain a (un n) (Xn n)
  let Q (m : ℕ) := bnc05Exhaustion a u X m
  let F (n : ℕ) (p : ℝ × ℝ) (j : Fin 3) := bnc05Jet (D n) (f n j) p
  have hfinite (n : ℕ) (j : Fin 3) := bnc05_finite_jet_bounds
    (Cext206.bn17_convex a (un n) (Xn n))
    (Cext206.bn17_uniqueDiff (hgeom n).1 (hgeom n).2) hC (hreg n j) (hbound n j)
  apply bnc05_diagonal_ascoli_eventually (f := F) (fun m => (bnc05_exhaustion hu hX).1 m |>.1)
  intro m
  have hQ : Q m ⊆ bnc05OpenPolygon a u X := by
    intro p hp
    rw [← (bnc05_exhaustion hu hX).2.2.1]
    exact mem_iUnion.mpr ⟨m,hp⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bnc05_compact_eventually_in_polygons hlu hlX
    ((bnc05_exhaustion hu hX).1 m).1 hQ)
  refine ⟨N,C,2*C,by positivity,?_⟩
  intro n hn
  have hs : Q m ⊆ D n := hN n hn
  refine ⟨continuousOn_pi.mpr (fun j => ((hfinite n j).1.mono hs)),?_,?_⟩
  · intro p hp
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro j
    exact (hfinite n j).2.1 p (hs hp)
  · intro p hp z hz
    apply (dist_pi_le_iff (by positivity : 0 ≤ 2*C*dist p z)).mpr
    intro j
    exact (hfinite n j).2.2 p (hs hp) z (hs hz)

end CriticalCollapse.BnChainD
