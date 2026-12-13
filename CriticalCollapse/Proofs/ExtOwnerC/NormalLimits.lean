module

public import CriticalCollapse.Proofs.P51x289.LocalLimit
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.C3Fwd.NormalJetLimits

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set Filter Topology P51x289

/-- Graph node P51E3-BASE, limit calculus:
local joint convergence gives convergence of the actual normal jets on
the moving auxiliary domains to the jets on the full exterior domain. -/
theorem localCkLimit_normal_tendsto {m j : ℕ} {uIn V₀ : ℝ}
    (hV : 0 < V₀) {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → ε < -uIn → ContDiffOn ℝ m (F ε) (exteriorAux uIn ε V₀))
    (hf : ContDiffOn ℝ m f (exterior uIn V₀))
    (hlim : localCkLimit m uIn V₀ F f) (hj : j ≤ m)
    {p : ℝ × ℝ} (hp : p ∈ exterior uIn V₀) :
    Tendsto (fun ε => ((partialV (exteriorAux uIn ε V₀))^[j] (F ε)) p)
      (𝓝[>] (0:ℝ)) (𝓝 (((partialV (exterior uIn V₀))^[j] f) p)) := by
  let e := -p.1/2
  have he : 0 < e := by dsimp [e]; linarith [hp.1.2]
  have hei : e < -uIn := by dsimp [e]; linarith [hp.1.1,hp.1.2]
  have ha : uIn < -e := by linarith
  let K := exteriorAux uIn e V₀
  have hpK : p ∈ K := ⟨⟨hp.1.1,by dsimp [e]; linarith [hp.1.2]⟩,hp.2⟩
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hV)
  have hsubE : K ⊆ exterior uIn V₀ := fun q hq => ⟨⟨hq.1.1,by linarith [hq.1.2]⟩,hq.2⟩
  have hjE : ContDiffOn ℝ j f (exterior uIn V₀) := hf.of_le (by exact_mod_cast hj)
  have hlocal : ∀ ε ∈ Ioo 0 e, ContDiffOn ℝ j (F ε) K := by
    intro ε hε
    apply ((hF ε hε.1 (hε.2.trans hei)).of_le (by exact_mod_cast hj)).mono
    intro q hq
    exact ⟨⟨hq.1.1,hq.1.2.trans (by linarith [hε.2])⟩,hq.2⟩
  have ht := (C3Fwd.p53gConv_normal_jet_limit hK he j hlocal
    (hjE.mono hsubE) (hlim e he hei j hj)).tendsto_at hpK
  have hE := normal_subset hsubE hK
    (Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico
      ⟨uIn,⟨le_rfl,by linarith⟩,uIn/2,⟨by linarith,by linarith⟩,by linarith⟩ |>.prod (uniqueDiffOn_Icc hV))
    j hjE hpK
  rw [hE] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with ε hε hεe
  have hsub : K ⊆ exteriorAux uIn ε V₀ := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans (by linarith)⟩,hq.2⟩
  exact normal_subset hsub hK
    ((uniqueDiffOn_Icc (show uIn < -ε by linarith)).prod (uniqueDiffOn_Icc hV))
    j ((hF ε hε (hεe.trans hei)).of_le (by exact_mod_cast hj)) hpK

/-- Graph node P51E3-BASE, tangential limit calculus
: first u derivatives converge on the actual
source and target domains, including their closed vertical boundaries. -/
theorem localCkLimit_partialU_tendsto {m : ℕ} {uIn V₀ : ℝ}
    (hm : 1 ≤ m) (hV : 0 < V₀) {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → ε < -uIn → ContDiffOn ℝ m (F ε) (exteriorAux uIn ε V₀))
    (hf : ContDiffOn ℝ m f (exterior uIn V₀))
    (hlim : localCkLimit m uIn V₀ F f)
    {p : ℝ × ℝ} (hp : p ∈ exterior uIn V₀) :
    Tendsto (fun ε => partialU (exteriorAux uIn ε V₀) (F ε) p)
      (𝓝[>] (0:ℝ)) (𝓝 (partialU (exterior uIn V₀) f p)) := by
  let e := -p.1/2
  have he : 0 < e := by dsimp [e]; linarith [hp.1.2]
  have hei : e < -uIn := by dsimp [e]; linarith [hp.1.1,hp.1.2]
  have ha : uIn < -e := by linarith
  let K := exteriorAux uIn e V₀
  have hpK : p ∈ K := ⟨⟨hp.1.1,by dsimp [e]; linarith [hp.1.2]⟩,hp.2⟩
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hV)
  have hsubE : K ⊆ exterior uIn V₀ := fun q hq => ⟨⟨hq.1.1,by linarith [hq.1.2]⟩,hq.2⟩
  have ht := (C3Fwd.p53gConv_zero_jet_limit
    (C3Fwd.p53gConv_fderiv_jet_limit hK 0 (hlim e he hei 1 hm))).tendsto_at hpK
  have ht' := ((ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.tendsto _).comp ht
  have hfD := hf.differentiableOn (by exact_mod_cast (show m ≠ 0 by omega))
  change Tendsto (fun ε => partialU K (F ε) p) _ (𝓝 (partialU K f p)) at ht'
  rw [Model2.partialU_subset hsubE hK hpK (hfD p hp)] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with ε hε hεe
  have hsub : K ⊆ exteriorAux uIn ε V₀ := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans (by linarith)⟩,hq.2⟩
  exact Model2.partialU_subset hsub hK hpK
    ((hF ε hε (hεe.trans hei)).differentiableOn
      (by exact_mod_cast (show m ≠ 0 by omega)) p (hsub hpK))

end CriticalCollapse.ExtOwnerC
