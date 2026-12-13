module

public import CriticalCollapse.Proofs.C3Fwd.ClosedLimit
public import CriticalCollapse.Proofs.ExtOwnerC.NormalRatesComplete

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, normal part of C2 (P52-GAPS L268–273):
normal Cauchy rates on the actual moving rectangles give compatible
classical C^m limits on every closed V slice. The rate holds on the
entire moving rectangle, including its outgoing endpoint. This is an
analytic step; joint differentiability in u remains a separate obligation. -/
theorem p53gConv_normal_slice_limit {m : ℕ} {a T C χ : ℝ}
    {X : ℝ → ℝ × ℝ → ℝ} (ha : a < 0) (hT : 0 < T) (hχ : 0 < χ)
    (hreg : ∀ ε : ℝ, 0 < ε → ε < -a → ContDiffOn ℝ m (X ε) (exteriorAux a ε T))
    (hCauchy : ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -a → ∀ p ∈ exteriorAux a ε T,
      ∀ j ≤ m, |((partialV (exteriorAux a ε T))^[j] (fun q => X δ q-X ε q)) p| ≤ C*ε^χ) :
    ∃ g : ℝ × ℝ → ℝ,
      (∀ u ∈ Ico a 0, ContDiffOn ℝ m (fun V => g (u,V)) (Icc 0 T) ∧
        ∀ j ≤ m, TendstoUniformlyOn
          (fun ε V => iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V)
          (iteratedDerivWithin j (fun W => g (u,W)) (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T)) ∧
      (∀ ε : ℝ, 0 < ε → ε < -a → ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ m,
        |iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => g (u,W)) (Icc 0 T) V| ≤ C*ε^χ) := by
  classical
  have hslice : ∀ u : ℝ, ∃ g : ℝ → ℝ, u ∈ Ico a 0 →
      ContDiffOn ℝ m g (Icc 0 T) ∧ ∀ j ≤ m, TendstoUniformlyOn
        (fun ε V => iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V)
        (iteratedDerivWithin j g (Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc 0 T) := by
    intro u
    by_cases hu : u ∈ Ico a 0
    · let e0 := -u/2
      have he0 : 0 < e0 := by dsimp [e0]; linarith [hu.2]
      have he0a : e0 < -a := by dsimp [e0]; linarith [hu.1,hu.2]
      have huε (ε : ℝ) (hε : ε ∈ Ioo 0 e0) : u ∈ Icc a (-ε) :=
        ⟨hu.1,by dsimp [e0] at hε; linarith [hε.2,hu.2]⟩
      obtain ⟨g,hg,hgj⟩ := p53gConv_closed_interval_Ck m (C := C) hT he0 hχ
        (fun ε hε => (hreg ε hε.1 (hε.2.trans he0a)).comp
          (contDiffOn_const.prodMk contDiffOn_id) (fun V hV => ⟨huε ε hε,hV⟩))
        (by
          intro j hj δ ε hδ hδε hεup V hV
          let D := exteriorAux a ε T
          have hsε := hreg ε (hδ.trans hδε) (hεup.trans he0a)
          have hsδ := hreg δ hδ (hδε.trans (hεup.trans he0a))
          have hsub : D ⊆ exteriorAux a δ T :=
            prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
          have huD := huε ε ⟨hδ.trans hδε,hεup⟩
          have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc (by linarith : a < -ε)).prod (uniqueDiffOn_Icc hT)
          have hrδ := hsδ.mono hsub
          have hh := hCauchy δ ε hδ hδε (hεup.trans he0a) (u,V) ⟨huD,hV⟩ j hj
          rw [Cm232.normal_sub hD j (hrδ.of_le (by exact_mod_cast hj))
            (hsε.of_le (by exact_mod_cast hj)) ⟨huD,hV⟩] at hh
          dsimp only [D,exteriorAux] at hh
          rw [GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD huD j
              (hrδ.of_le (by exact_mod_cast hj)) V hV,
            GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD huD j
              (hsε.of_le (by exact_mod_cast hj)) V hV] at hh
          exact hh)
      exact ⟨g,fun _ => ⟨hg,fun j hj => (hgj j hj).1⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose g hg using hslice
  refine ⟨fun p => g p.1 p.2,?_,?_⟩
  · intro u hu
    exact hg u hu
  · intro ε hε hεa u hu V hV j hj
    have hu0 : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
    have ht := (((hg u hu0).2 j hj).tendsto_at hV).sub_const
      (iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V)
    have hb : ∀ᶠ δ in 𝓝[>] (0:ℝ),
        |iteratedDerivWithin j (fun W => X δ (u,W)) (Icc 0 T) V-
          iteratedDerivWithin j (fun W => X ε (u,W)) (Icc 0 T) V| ≤ C*ε^χ := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
      let D := exteriorAux a ε T
      have hsε := hreg ε hε hεa
      have hsδ := hreg δ hδ (hδε.trans hεa)
      have hsub : D ⊆ exteriorAux a δ T :=
        prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
      have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc (by linarith : a < -ε)).prod (uniqueDiffOn_Icc hT)
      have hrδ := hsδ.mono hsub
      have hh := hCauchy δ ε hδ hδε hεa (u,V) ⟨hu,hV⟩ j hj
      rw [Cm232.normal_sub hD j (hrδ.of_le (by exact_mod_cast hj))
        (hsε.of_le (by exact_mod_cast hj)) ⟨hu,hV⟩] at hh
      dsimp only [D,exteriorAux] at hh
      rw [GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD hu j
          (hrδ.of_le (by exact_mod_cast hj)) V hV,
        GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hD hu j
          (hsε.of_le (by exact_mod_cast hj)) V hV] at hh
      exact hh
    simpa only [Real.norm_eq_abs,abs_sub_comm] using le_of_tendsto ht.norm
      (hb.mono (fun δ h => by simpa only [Real.norm_eq_abs] using h))

end CriticalCollapse.C3Fwd
