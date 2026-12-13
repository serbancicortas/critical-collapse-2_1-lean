module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Model.PartialV
public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology
open scoped Pointwise

/-- The translated-top-data field `(r, log Ω², φ)` in
, with the exact Def. 6.1 lapse formula.
The background chart is fixed, and its outgoing derivative is within Dbg. -/
noncomputable def bndTopData (Dbg : Set (ℝ × ℝ))
    (Ωbg rbg φbg : ℝ × ℝ → ℝ) (ε ζ : ℝ) : ℝ × (ℝ × ℝ) :=
  let p := (Elem.uEps ε, ζ)
  (rbg p,
    (ε*(2-ε)*Real.log 2 + (1-ε)^2*
      (Real.log (Ωbg p)-Real.log (partialV Dbg rbg p)) +
        Real.log (partialV Dbg rbg p),
      (1-ε)*φbg p))

/-- Graph node BND-DATA, compact carrier
: continuity of the moving top
endpoint and of u_epsilon makes the source variable-width carrier
compact. No uniform bound is added as a source premise. -/
theorem bndData_compact_carrier {εa εb δ : ℝ} {X : ℝ → ℝ}
    (hεa : 0 < εa) (hX : ContinuousOn X (Icc εa εb)) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc εa εb ∧
      Elem.uEps p.1+δ/4 ≤ p.2 ∧ p.2 ≤ X p.1} := by
  let J := Icc εa εb
  let lower (ε : ℝ) := Elem.uEps ε+δ/4
  have hl : ContinuousOn lower J :=
    (Elem.bn01_continuousOn.mono (fun _ h => hεa.trans_le h.1)).add_const (δ/4)
  have hS : IsClosed {p : ℝ × ℝ | p.1 ∈ J ∧ lower p.1 ≤ p.2} :=
    isClosed_Icc.epigraph hl
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ J ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ X p.1} := by
    convert hS.isClosed_le continuousOn_snd
      (hX.comp continuousOn_fst (fun _ h => h.1)) using 1
    ext p
    simp only [mem_ofPred_eq,and_assoc,Function.comp_apply]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
  intro p hp
  have hlp : |lower p.1| ≤ B := by simpa only [Real.norm_eq_abs] using hB p.1 hp.1
  have hxp : |X p.1| ≤ M := by simpa only [Real.norm_eq_abs] using hM p.1 hp.1
  exact ⟨hp.1,⟨(abs_le.mp hlp).1.trans hp.2.1,hp.2.2.trans (abs_le.mp hxp).2⟩⟩

/-- Graph node BND-DATA, translation calculus
: jets of a translated field on the
fixed comparison interval equal the original jets on its top-data
domain. This includes both endpoints and uses only within derivatives. -/
theorem topData_translated_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c d s : ℝ} {j : ℕ}
    (hab : a < b) (hf : ContDiffOn ℝ j f (Icc c d))
    (hm : MapsTo (fun ξ : ℝ => ξ+s) (Icc a b) (Icc c d))
    {ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    iteratedDerivWithin j (fun ζ => f (ζ+s)) (Icc a b) ξ =
      iteratedDerivWithin j f (Icc c d) (ξ+s) := by
  have ha := hm (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have hb := hm (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  have hcd : c < d := by linarith [ha.1, hb.2]
  have hshift : s +ᵥ Icc a b = Icc (a+s) (b+s) := by
    change (fun x : ℝ => s+x) '' Icc a b = _
    simpa only [add_comm s] using image_const_add_Icc s a b
  rw [iteratedDerivWithin_comp_add_const, hshift]
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset
    (show Icc (a+s) (b+s) ⊆ Icc c d from fun y hy => by
      have h := hm (show y-s ∈ Icc a b from
        ⟨by linarith [hy.1],by linarith [hy.2]⟩)
      simpa only [sub_add_cancel] using h)
    (uniqueDiffOn_Icc (by linarith : a+s < b+s)) (uniqueDiffOn_Icc hcd) hf
    (show ξ+s ∈ Icc (a+s) (b+s) from ⟨by linarith [hξ.1],by linarith [hξ.2]⟩)]

/-- Graph node BND-DATA, compact-jet argument
: joint continuity of the order-0/1/2
top jets on the stated compact set gives C² convergence of the
translated data on the whole fixed comparison interval. Here G is
the source top-data field (in the application, bndTopData). No
modulus or higher derivative is assumed. Establishing the source
background regularity for that actual field remains an input. -/
theorem bndData_uniform_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {X : ℝ → ℝ} {εn : ℕ → ℝ}
    {εa εb ε₀ δ θ : ℝ}
    (hεa : 0 < εa) (hε₀ : ε₀ ∈ Icc εa εb)
    (hεn : ∀ n, εn n ∈ Icc εa εb) (hlim : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hθ : 0 < θ)
    (hI : Elem.uEps ε₀+δ/2 < X ε₀-θ)
    (hX : ContinuousOn X (Icc εa εb))
    (hreg : ∀ ε ∈ Icc εa εb,
      ContDiffOn ℝ 2 (G ε) (Icc (Elem.uEps ε) (X ε)))
    (hG : ∀ j : ℕ, j ≤ 2 → ContinuousOn
      (fun p : ℝ × ℝ => iteratedDerivWithin j (G p.1)
        (Icc (Elem.uEps p.1) (X p.1)) p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc εa εb ∧
        Elem.uEps p.1+δ/4 ≤ p.2 ∧ p.2 ≤ X p.1}) :
    ∀ j : ℕ, j ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => G (εn n) (ξ+(Elem.uEps (εn n)-Elem.uEps ε₀)))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      (iteratedDerivWithin j (G ε₀) (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      atTop (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)) := by
  let J := Icc εa εb
  let I := Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)
  let K := {p : ℝ × ℝ | p.1 ∈ J ∧ Elem.uEps p.1+δ/4 ≤ p.2 ∧ p.2 ≤ X p.1}
  let s (n : ℕ) := Elem.uEps (εn n)-Elem.uEps ε₀
  have hcompact := bndData_compact_carrier (δ := δ) hεa hX
  have hlimJ : Tendsto εn atTop (𝓝[J] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hεn⟩
  have hu : ContinuousOn Elem.uEps J :=
    Elem.bn01_continuousOn.mono (fun _ h => hεa.trans_le h.1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Function.comp_def, sub_self] using
      ((hu ε₀ hε₀).tendsto.comp hlimJ).sub_const (Elem.uEps ε₀)
  have hxlim := (hX ε₀ hε₀).tendsto.comp hlimJ
  have hupper : ∀ᶠ n in atTop, X ε₀-θ+s n ≤ X (εn n) := by
    have hl : Tendsto (fun n => X (εn n)-s n) atTop (𝓝 (X ε₀)) := by
      simpa using hxlim.sub hs
    filter_upwards [hl.eventually (eventually_gt_nhds (by linarith : X ε₀-θ < X ε₀))]
      with n hn
    linarith
  have hbase (ξ : ℝ) (hξ : ξ ∈ I) : (ε₀,ξ) ∈ K :=
    ⟨hε₀, by dsimp [I] at hξ; dsimp [K]; linarith [hξ.1],
      by dsimp [I] at hξ; dsimp [K]; linarith [hξ.2]⟩
  have hmove : ∀ᶠ n in atTop, ∀ ξ ∈ I, (εn n,ξ+s n) ∈ K := by
    filter_upwards [hupper] with n hn ξ hξ
    refine ⟨hεn n, ?_, ?_⟩
    · dsimp [s, I] at *
      linarith [hξ.1]
    · dsimp [I] at hξ
      linarith [hξ.2]
  intro j hj
  have huc := hcompact.uniformContinuousOn_of_continuous (hG j hj)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨κ,hκ,hκmod⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  filter_upwards [hmove,
    Metric.tendsto_nhds.mp hlim κ hκ,
    Metric.tendsto_nhds.mp hs κ hκ] with n hn hnε hns ξ hξ
  have hnmap : MapsTo (fun ξ : ℝ => ξ+s n) I (Icc (Elem.uEps (εn n)) (X (εn n))) := by
    intro ζ hζ
    have hk := hn ζ hζ
    exact ⟨by linarith [hk.2.1],hk.2.2⟩
  have hbasemap : MapsTo (fun ξ : ℝ => ξ+(0 : ℝ)) I (Icc (Elem.uEps ε₀) (X ε₀)) := by
    intro ζ hζ
    have hk := hbase ζ hζ
    exact ⟨by linarith [hk.2.1],by simpa using hk.2.2⟩
  rw [topData_translated_jet hI ((hreg _ (hεn n)).of_le (by exact_mod_cast hj)) hnmap hξ]
  have heq := topData_translated_jet hI
    ((hreg _ hε₀).of_le (by exact_mod_cast hj)) hbasemap hξ
  simp only [add_zero] at heq
  rw [heq]
  apply hκmod (ε₀,ξ) (hbase ξ hξ) (εn n,ξ+s n) (hn ξ hξ)
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa only [dist_comm] using hnε,
    by simpa only [Real.dist_eq, sub_add_cancel_left, dist_zero_right, Real.norm_eq_abs,
      abs_sub_comm, add_sub_cancel_left, abs_neg] using hns⟩

end CriticalCollapse.BnChainE
