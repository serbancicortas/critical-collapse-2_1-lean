module

public import CriticalCollapse.Proofs.Ren227.Main

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(D51 L1951–1966, source L2055–2058): the auxiliary development has the
background ingoing trace and the prescribed outgoing Taylor and radius traces. -/
theorem development_traces {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (hS : 0 < S) (hy0 : y 0 = r (-ε,0))
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    (∀ u ∈ Icc uIn (-ε), m.radius (u,0) = r (u,0) ∧
      m.lapse (u,0) = Ω2 (u,0) ∧ m.scalar (u,0) = φ (u,0)) ∧
    (∀ V ∈ Icc 0 T,
      m.scalar (-ε,V) = Ode.taylorPoly k (Data223.backgroundJet S ε φ) V ∧
      Real.log (m.lapse (-ε,V)) =
        Ode.taylorPoly k (Data223.backgroundJet S ε (fun p => Real.log (Ω2 p))) V ∧
      m.radius (-ε,V) = y V) := by
  have ht := Data223.auxiliaryDatum_traces (k := k) (S := S) (Ω2 := Ω2) (φ := φ) hy0
  constructor
  · intro u hu
    have hp : (u,0) ∈ Geom.dataR uIn (-ε) 0 T := Or.inr ⟨hu,rfl⟩
    have er := m.data.2.1 hp
    have eΩ := m.data.1 hp
    have eφ := m.data.2.2 hp
    change m.radius (u,0) = (Data223.auxiliaryDatum k ε S Ω2 r φ y (u,0)).1 at er
    change m.lapse (u,0) = Real.exp (Data223.auxiliaryDatum k ε S Ω2 r φ y (u,0)).2.1 at eΩ
    change m.scalar (u,0) = (Data223.auxiliaryDatum k ε S Ω2 r φ y (u,0)).2.2 at eφ
    rw [ht.1 u] at er eΩ eφ
    have hΩpos := hs.2.2.2.2.2.1 (u,0) ⟨hu, by constructor <;> linarith⟩
    exact ⟨er, by simpa only [Data223.backgroundTrace, Real.exp_log hΩpos] using eΩ, eφ⟩
  · intro V hV
    have hp : (-ε,V) ∈ Geom.dataR uIn (-ε) 0 T := Or.inl ⟨rfl,hV⟩
    have er := m.data.2.1 hp
    have eΩ := m.data.1 hp
    have eφ := m.data.2.2 hp
    change m.radius (-ε,V) = (Data223.auxiliaryDatum k ε S Ω2 r φ y (-ε,V)).1 at er
    change m.lapse (-ε,V) = Real.exp (Data223.auxiliaryDatum k ε S Ω2 r φ y (-ε,V)).2.1 at eΩ
    change m.scalar (-ε,V) = (Data223.auxiliaryDatum k ε S Ω2 r φ y (-ε,V)).2.2 at eφ
    rw [ht.2 V] at er eΩ eφ
    refine ⟨eφ, ?_, er⟩
    rw [eΩ]
    exact Real.log_exp _

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L1971–1973, L2055): all radius and log-lapse jets agree on the
ingoing data edge of the actual auxiliary domain. The nondegenerate
strip used for transport follows from the development's relative openness. -/
theorem development_bottomJets {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hεin : ε < -uIn) (hT : 0 < T) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (hr : ∀ p ∈ Icc uIn (-ε) ×ˢ Icc (-S) 0, 0 < r p)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    ∀ u ∈ Icc uIn (-ε),
      (∀ j ≤ k+1, ((partialV m.domain)^[j] m.radius) (u,0) =
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] r) (u,0)) ∧
      (∀ j ≤ k, ((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,0) =
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j]
          (fun p => Real.log (Ω2 p))) (u,0)) := by
  have hab : uIn < -ε := by linarith
  have hb : -ε ∈ Icc uIn (-ε) := ⟨hab.le, le_rfl⟩
  have h0K : (0 : ℝ) ∈ Icc (-S) 0 := ⟨by linarith, le_rfl⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hbottom : ∀ u ∈ Icc uIn (-ε), (u,0) ∈ m.domain :=
    fun u hu => m.contains (Or.inr ⟨hu,rfl⟩)
  obtain ⟨hBtrace,hLtrace⟩ := development_traces hs hS hy0 m
  obtain ⟨t, ht, htT, hstrip⟩ := Ren227.exists_bottomStrip hT m.relativeOpen hbottom
  let Q := Icc uIn (-ε) ×ˢ Icc 0 t
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc ht)
  have hsolQ : IsDoubleNullSolution k Λ Q m.lapse m.radius m.scalar :=
    Model2.isDoubleNullSolution_mono m.solution hstrip hQ
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.le⟩
  have htSub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
  let N : Bnc04b.AuxiliaryJetInterface k Λ :=
    { a := uIn, b := -ε, x0 := 0, J := Icc 0 t, K := Icc (-S) 0, ab := hab,
      ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
      nontrivJ := ⟨0,h0t,t,⟨ht.le,le_rfl⟩,ht.ne⟩,
      nontrivK := ⟨-S,⟨le_rfl,by linarith⟩,0,h0K,by linarith⟩,
      memJ := h0t, memK := h0K,
      left := ⟨m.lapse,m.radius,m.scalar,hsolQ,
        fun p hp => m.positive p (hstrip hp) (by simp)⟩,
      right := ⟨Ω2,r,φ,hs,hr⟩,
      radius := fun u hu => (hBtrace u hu).1,
      lapse := fun u hu => (hBtrace u hu).2.1,
      scalar := fun u hu => (hBtrace u hu).2.2 }
  have hTφ : EqOn (fun V => m.scalar (-ε,V))
      (Ode.taylorPoly k (Data223.backgroundJet S ε φ)) (Icc 0 t) :=
    fun V hV => (hLtrace V (htSub hV)).1
  have hTω : EqOn (fun V => Real.log (m.lapse (-ε,V)))
      (Ode.taylorPoly k (Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)))) (Icc 0 t) :=
    fun V hV => (hLtrace V (htSub hV)).2.1
  have hinit : partialV Q m.radius (-ε,0) = partialV B r (-ε,0) := by
    have ha := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc ht) hQ hb 1
      (hsolQ.2.2.2.1.of_le (by exact_mod_cast Nat.le_add_left 1 k)) 0 h0t
    have hbkg := Data223.backgroundJet_eq_partialV hab hS hs.2.1 hs.2.2.2.1
      (Nat.le_add_left 1 k)
    simp only [Function.iterate_one, iteratedDerivWithin_one] at ha hbkg
    rw [ha, derivWithin_congr (fun V hV => (hLtrace V (htSub hV)).2.2)
      ((hLtrace 0 h0T).2.2), derivWithin_subset htSub (uniqueDiffOn_Icc ht 0 h0t)
        (hy.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) 0 h0T), hy1]
    exact hbkg
  have hjets := Bnc04b.auxiliarySolutionsVanishingOnV0_jetsAtUEpsAndTransport
    N rfl hTφ hTω hinit
  have hω : ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) m.domain :=
    m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  intro u hu
  constructor
  · intro j hj
    rw [← Ren227.iterate_partialV_subset hstrip hQ m.solution.2.1 m.solution.2.2.2.1 hj
      (show (u,0) ∈ Q from ⟨hu,h0t⟩)]
    exact (hjets u hu).1 j hj
  · intro j hj
    rw [← Ren227.iterate_partialV_subset hstrip hQ m.solution.2.1 hω hj
      (show (u,0) ∈ Q from ⟨hu,h0t⟩)]
    exact (hjets u hu).2.1 j hj

end CriticalCollapse.Bt233
