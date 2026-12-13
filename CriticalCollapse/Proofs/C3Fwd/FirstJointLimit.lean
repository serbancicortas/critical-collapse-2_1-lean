module

public import CriticalCollapse.Proofs.C3Fwd.FirstJointRates

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, compatibility of the joint and normal limits
(P52-GAPS L268–273): the joint closed-rectangle C1 limit equals any
already constructed pointwise limit. Its actual Frechet jets converge
at the original power rate, including the closed boundary. -/
theorem p53gConv_C1_of_value_limit
    {a b T ε₀ C χ : ℝ} {F : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T) (hε₀ : 0 < ε₀) (hχ : 0 < χ)
    (hF : ∀ ε ∈ Ioo 0 ε₀, ContDiffOn ℝ 1 (F ε) (Icc a b ×ˢ Icc 0 T))
    (hCauchy : ∀ j ≤ 1, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε₀ →
      ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ j (F δ) (Icc a b ×ˢ Icc 0 T) p-
        iteratedFDerivWithin ℝ j (F ε) (Icc a b ×ˢ Icc 0 T) p‖ ≤ C*ε^χ)
    (hg : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      Tendsto (fun ε => F ε p) (𝓝[>] (0:ℝ)) (𝓝 (g p))) :
    ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc 0 T) ∧ ∀ j ≤ 1,
      TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F ε) (Icc a b ×ˢ Icc 0 T))
        (iteratedFDerivWithin ℝ j g (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a b ×ˢ Icc 0 T,
        ‖iteratedFDerivWithin ℝ j (F ε) (Icc a b ×ˢ Icc 0 T) p-
          iteratedFDerivWithin ℝ j g (Icc a b ×ˢ Icc 0 T) p‖ ≤ C*ε^χ := by
  let K := Icc a b ×ˢ Icc 0 T
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hcl : closure (interior K)=K := by
    apply le_antisymm
    · exact (closure_mono interior_subset).trans (isClosed_Icc.prod isClosed_Icc).closure_subset
    · exact Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
        ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
        ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  obtain ⟨g0,hg0,hjets⟩ := p53gConv_closed_Ck 1
    ((convex_Icc a b).prod (convex_Icc 0 T)) hcl hK hε₀ hχ ℝ F hF hCauchy
  have heq : EqOn g g0 K := by
    intro p hp
    have hh := (hjets 0 (by omega)).1.tendsto_at hp
    have hv : Tendsto (fun ε => F ε p) (𝓝[>] (0:ℝ)) (𝓝 (g0 p)) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      simpa only [dist_iteratedFDerivWithin_zero] using Metric.tendsto_nhds.mp hh e he
    exact tendsto_nhds_unique (hg p hp) hv
  refine ⟨hg0.congr heq,?_⟩
  intro j hj
  have hjetsEq : EqOn (iteratedFDerivWithin ℝ j g K) (iteratedFDerivWithin ℝ j g0 K) K :=
    fun p hp => iteratedFDerivWithin_congr heq hp j
  refine ⟨(hjets j hj).1.congr_right (fun p hp => (hjetsEq hp).symm),?_⟩
  intro ε hε p hp
  rw [hjetsEq hp]
  exact (hjets j hj).2 ε hε p hp

/-- Graph node P53G-CONV, first total-order limit on the actual family
(P52-GAPS L249–273): one global choice of all three limit fields is
jointly C1 on every closed compact rectangle and has compatible normal
slices of orders k, k, k+1 with all incoming normal jets. No joint
Cauchy estimate or independently specified derivative limit is assumed. -/
theorem p53gConv_actual_joint_C1_limits
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∃ φE lE rE : ℝ × ℝ → ℝ,
      (∀ ε₀ ∈ Ioo 0 (-a),
        let K := exteriorAux a ε₀ T
        ContDiffOn ℝ 1 φE K ∧ ContDiffOn ℝ 1 lE K ∧ ContDiffOn ℝ 1 rE K ∧
        ∃ C > 0, ∀ j ≤ 1,
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.scalar ε) K)
            (iteratedFDerivWithin ℝ j φE K) (𝓝[>] (0:ℝ)) K ∧
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K)
            (iteratedFDerivWithin ℝ j lE K) (𝓝[>] (0:ℝ)) K ∧
          TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F.radius ε) K)
            (iteratedFDerivWithin ℝ j rE K) (𝓝[>] (0:ℝ)) K ∧
          ∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ K,
            ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φE K p‖+
            ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p-iteratedFDerivWithin ℝ j lE K p‖+
            ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C*ε^χ) ∧
      (∀ u ∈ Ico a 0,
        ContDiffOn ℝ k (fun V => φE (u,V)) (Icc 0 T) ∧
        ContDiffOn ℝ k (fun V => lE (u,V)) (Icc 0 T) ∧
        ContDiffOn ℝ (k+1:ℕ) (fun V => rE (u,V)) (Icc 0 T)) ∧
      (∀ u ∈ Ico a 0, ∀ j m : ℕ, j ≤ k → m ≤ k+1 →
        iteratedDerivWithin j (fun W => φE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] B.scalar) (u,0) ∧
        iteratedDerivWithin j (fun W => lE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0) ∧
        iteratedDerivWithin m (fun W => rE (u,W)) (Icc 0 T) 0 =
          ((partialV B.domain)^[m] B.radius) (u,0)) := by
  obtain ⟨Uj,Vj,hUj,hUj1,hVj,hVj1,hjoint⟩ :=
    p53gConv_actual_first_jets_cauchy n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨N,Un,Vn,hN,hUn,_hUn1,hVn,_hVn1,hnormal⟩ :=
    p53gConv_actual_normal_limits n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Uj Un,min Vj Vn,lt_min hUj hUn,(min_le_left _ _).trans hUj1,
    lt_min hVj hVn,(min_le_left _ _).trans hVj1,?_⟩
  intro a T ha haU hT hTV B F
  obtain ⟨φE,lE,rE,hNreg,hNconv,_hNrate,hNmatch⟩ :=
    hnormal a T ha (haU.trans (min_le_right _ _)) hT (hTV.trans (min_le_right _ _)) B F
  refine ⟨φE,lE,rE,?_,hNreg,hNmatch⟩
  intro ε₀ hε₀
  dsimp only
  let K := exteriorAux a ε₀ T
  obtain ⟨C,hC,hc⟩ := hjoint ε₀ hε₀.1
  have hjC := hc a T hε₀.2 (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have hreg (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :=
    F.solution ε hε.1 (hε.2.trans hε₀.2)
  have hsub (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) : K ⊆ exteriorAux a ε T :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith only [hε.2])) Subset.rfl
  have hpt (p : ℝ × ℝ) (hp : p ∈ K) : p.1 ∈ Ico a 0 :=
    ⟨hp.1.1,hp.1.2.trans_lt (neg_neg_of_pos hε₀.1)⟩
  have hφlim (p : ℝ × ℝ) (hp : p ∈ K) :
      Tendsto (fun ε => F.scalar ε p) (𝓝[>] (0:ℝ)) (𝓝 (φE p)) := by
    simpa only [iteratedDerivWithin_zero] using
      ((hNconv p.1 (hpt p hp) 0 0 (by omega) (by omega)).1.tendsto_at hp.2)
  have hllim (p : ℝ × ℝ) (hp : p ∈ K) :
      Tendsto (fun ε => Real.log (F.lapse ε p)) (𝓝[>] (0:ℝ)) (𝓝 (lE p)) := by
    simpa only [iteratedDerivWithin_zero] using
      ((hNconv p.1 (hpt p hp) 0 0 (by omega) (by omega)).2.1.tendsto_at hp.2)
  have hrlim (p : ℝ × ℝ) (hp : p ∈ K) :
      Tendsto (fun ε => F.radius ε p) (𝓝[>] (0:ℝ)) (𝓝 (rE p)) := by
    simpa only [iteratedDerivWithin_zero] using
      ((hNconv p.1 (hpt p hp) 0 0 (by omega) (by omega)).2.2.tendsto_at hp.2)
  have hab : a < -ε₀ := by linarith only [hε₀.2]
  have extract {x y z v : ℝ} (hh : x+y+z ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x ≤ v ∧ y ≤ v ∧ z ≤ v := ⟨by linarith,by linarith,by linarith⟩
  have hφ := p53gConv_C1_of_value_limit (C := C) hab hT hε₀.1 hχ
    (fun ε hε => ((hreg ε hε).2.2.2.2.1.mono (hsub ε hε)).of_le (by exact_mod_cast (show 1 ≤ k by omega)))
    (by intro j hj δ ε hδ hδε hεup p hp
        exact (extract (hjC δ ε hδ hδε hεup.le j hj p hp) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)).1)
    hφlim
  have hl := p53gConv_C1_of_value_limit (C := C) hab hT hε₀.1 hχ
    (fun ε hε => (((hreg ε hε).2.2.1.log (fun p hp => ((hreg ε hε).2.2.2.2.2.1 p hp).ne')).mono
      (hsub ε hε)).of_le (by exact_mod_cast (show 1 ≤ k by omega)))
    (by intro j hj δ ε hδ hδε hεup p hp
        exact (extract (hjC δ ε hδ hδε hεup.le j hj p hp) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)).2.1)
    hllim
  have hr := p53gConv_C1_of_value_limit (C := C) hab hT hε₀.1 hχ
    (fun ε hε => ((hreg ε hε).2.2.2.1.mono (hsub ε hε)).of_le (by exact_mod_cast (show 1 ≤ k+1 by omega)))
    (by intro j hj δ ε hδ hδε hεup p hp
        exact (extract (hjC δ ε hδ hδε hεup.le j hj p hp) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)).2.2)
    hrlim
  refine ⟨hφ.1,hl.1,hr.1,3*C,by positivity,?_⟩
  intro j hj
  refine ⟨(hφ.2 j hj).1,(hl.2 j hj).1,(hr.2 j hj).1,?_⟩
  intro ε hε p hp
  have h1 := (hφ.2 j hj).2 ε hε p hp
  have h2 := (hl.2 j hj).2 ε hε p hp
  have h3 := (hr.2 j hj).2 ε hε p hp
  simp only [K,exteriorAux] at *
  linarith only [h1,h2,h3]

end CriticalCollapse.C3Fwd
