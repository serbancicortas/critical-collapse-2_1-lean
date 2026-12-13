module

public import CriticalCollapse.Proofs.BnChainB.SliceCharts
public import CriticalCollapse.Proofs.BnChainB.ChartMixed

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), the outgoing derivative
of an incoming chart pullback on its original closed domain. The chart
and its additive lapse correction depend only on the incoming coordinate.
No rectangular source or target domain is required. -/
theorem bncdCH_ambient_outgoing
    {D Dsrc : Set (ℝ × ℝ)} {S : Set ℝ} {x g : ℝ → ℝ}
    {f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hx : ContDiffOn ℝ 1 x S)
    (hg : ContDiffOn ℝ 1 g S) (hf : ContDiffOn ℝ 1 f Dsrc)
    (hproj : MapsTo Prod.snd D S)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) D Dsrc)
    (hid : EqOn F (fun p => f (p.1,x p.2)+g p.2) D) :
    EqOn (partialU D F) (fun p => partialU Dsrc f (p.1,x p.2)) D := by
  intro p hp
  have hxs := (hx.differentiableOn (by norm_num) p.2 (hproj hp)).hasDerivWithinAt
  have hgs := (hg.differentiableOn (by norm_num) p.2 (hproj hp)).hasDerivWithinAt
  have hxc := hxs.comp_hasFDerivWithinAt p
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p)) hproj
  have hgc := hgs.comp_hasFDerivWithinAt p
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p)) hproj
  have hpath := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p)).prodMk hxc
  have hfc := (hf.differentiableOn (by norm_num) _ (hmap hp)).hasFDerivWithinAt.comp p hpath hmap
  rw [DoubleNull.partialU_congr hid hp]
  have hc := DoubleNull.partialU_eq_of_hasFDerivWithinAt (hfc.fun_add hgc) (hD p hp)
  simpa [partialU, Function.comp_def] using hc

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), identification of the
mixed slice jets with the frozen source operator d_u d_xi^j on any
closed piece accumulated by its interior. Available regularity is C3;
j<=2 includes the third mixed derivative and both one-sided endpoints. -/
theorem bncdCH_ambient_mixed_slice
    {D : Set (ℝ × ℝ)} {s : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hs : UniqueDiffOn ℝ s)
    (hcl : D ⊆ closure (interior D)) (hF : ContDiffOn ℝ 3 F D)
    (u : ℝ) (hline : ∀ z ∈ s, (u,z) ∈ D)
    {j : ℕ} (hj : j ≤ 2) {z : ℝ} (hz : z ∈ s) :
    iteratedDerivWithin j (fun y => partialU D F (u,y)) s z =
      partialU D (((partialV D)^[j]) F) (u,z) := by
  have hfu : ContDiffOn ℝ j (partialU D F) D :=
    (Calc.contDiffOn_partialU hD hF).of_le (by exact_mod_cast hj)
  rw [bncdTU_slice_jet hD hs u hline j hfu z hz]
  exact Calc.iterate_partialV_partialU_comm hD hcl j
    (hF.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega))) (hline z hz)

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), uniform mixed transfer on
nonrectangular original closed pieces. Source estimates have precisely
the operator order d_u d_x^j. The logarithmic lapse Jacobian is included
in the field identity, and its outgoing derivative is derived to vanish.
The common constant precedes domains, functions, slices and points. -/
theorem bncdCH_ambient_mixed_transfer (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (D Dsrc : Set (ℝ × ℝ)) (S s t : Set ℝ)
      (u : ℝ) (x : ℝ → ℝ) (f ell F L : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → UniqueDiffOn ℝ Dsrc →
      UniqueDiffOn ℝ S → UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      D ⊆ closure (interior D) → Dsrc ⊆ closure (interior Dsrc) →
      ContDiffOn ℝ 3 F D → ContDiffOn ℝ 3 L D →
      ContDiffOn ℝ 3 f Dsrc → ContDiffOn ℝ 3 ell Dsrc →
      MapsTo Prod.snd D S →
      MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) D Dsrc →
      ContDiffOn ℝ 2 x S → s ⊆ S → MapsTo x s t →
      (∀ z ∈ S, K⁻¹ ≤ derivWithin x S z) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z ∈ s,
        |iteratedDerivWithin j x s z| ≤ K) →
      (∀ z ∈ s, (u,z) ∈ D) → (∀ y ∈ t, (u,y) ∈ Dsrc) →
      EqOn F (fun p => f (p.1,x p.2)) D →
      EqOn L (fun p => ell (p.1,x p.2)+Real.log (derivWithin x S p.2)) D →
      (∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
        |partialU Dsrc (((partialV Dsrc)^[j]) f) (u,y)| ≤ M ∧
        |partialU Dsrc (((partialV Dsrc)^[j]) ell) (u,y)| ≤ M) →
      ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
        |partialU D (((partialV D)^[j]) F) (u,z)| ≤ C ∧
        |partialU D (((partialV D)^[j]) L) (u,z)| ≤ C := by
  refine ⟨1+3*M*(K+1)^2,by positivity,?_⟩
  intro D Dsrc S s t u x f ell F L hD hDs hS hs ht hcl hcls
    hF hL hf hell hproj hmap hx hsub hm hlo hxB hline hlineSrc hidF hidL hsource
  have hK0 : 0 < K := by linarith
  have hlog : ContDiffOn ℝ 1 (fun z => Real.log (derivWithin x S z)) S :=
    (hx.derivWithin hS (m := 1) (by norm_num)).log
      (fun z hz => ((inv_pos.mpr hK0).trans_le (hlo z hz)).ne')
  have heF : EqOn (partialU D F) (fun p => partialU Dsrc f (p.1,x p.2)) D :=
    bncdCH_ambient_outgoing (g := fun _ => 0) hD (hx.of_le (by norm_num)) contDiffOn_const
      (hf.of_le (by norm_num)) hproj hmap (by simpa only [add_zero] using hidF)
  have heL := bncdCH_ambient_outgoing hD (hx.of_le (by norm_num)) hlog
    (hell.of_le (by norm_num)) hproj hmap hidL
  have hbound (a A : ℝ × ℝ → ℝ) (ha : ContDiffOn ℝ 3 a Dsrc)
      (hA : ContDiffOn ℝ 3 A D)
      (he : EqOn (partialU D A) (fun p => partialU Dsrc a (p.1,x p.2)) D)
      (hb : ∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
        |partialU Dsrc (((partialV Dsrc)^[j]) a) (u,y)| ≤ M)
      (j : ℕ) (hj : j ≤ 2) (z : ℝ) (hz : z ∈ s) :
      |partialU D (((partialV D)^[j]) A) (u,z)| ≤ 1+3*M*(K+1)^2 := by
    have haSlice : ContDiffOn ℝ 2 (fun y => partialU Dsrc a (u,y)) t :=
      (Calc.contDiffOn_partialU hDs ha).comp
        (contDiffOn_const.prodMk contDiffOn_id) hlineSrc
    have heq : EqOn (fun y => partialU D A (u,y))
        ((fun y => partialU Dsrc a (u,y)) ∘ x) s :=
      fun y hy => he (hline y hy)
    rw [← bncdCH_ambient_mixed_slice hD hs hcl hA u hline hj hz,
      iteratedDerivWithin_congr heq hz]
    apply (bncdCH_composition_bound_two K M hK0.le hM hs ht (hx.mono hsub)
      haSlice hm hxB (fun k hk y hy => ?_) j hj z hz).trans (by linarith)
    rw [bncdCH_ambient_mixed_slice hDs ht hcls ha u hlineSrc hk hy]
    exact hb k hk y hy
  intro j hj z hz
  exact ⟨hbound f F hf hF heF (fun k hk y hy => (hsource k hk y hy).1) j hj z hz,
    hbound ell L hell hL heL (fun k hk y hy => (hsource k hk y hy).2) j hj z hz⟩

end CriticalCollapse.BnChainB
