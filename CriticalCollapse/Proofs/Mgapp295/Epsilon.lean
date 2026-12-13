module

public import CriticalCollapse.Proofs.Mgapp295.GammaLimit
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology

/-- Graph node MG-APP#eps1-choice, largest-threshold argument
: an eventual property on positive epsilon has a
largest threshold at most one on whose open prefix it always holds.
The open upper endpoint is what permits the supremum to be admissible. -/
theorem mgApp_eps1_largest_of_eventually (P : ℝ → Prop)
    (hP : ∀ᶠ ε : ℝ in 𝓝[>] 0, P ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t, P ε} ε₁ := by
  let S : Set ℝ := {t | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t, P ε}
  have hne : S.Nonempty := ⟨0,by norm_num,by simp⟩
  have hb : BddAbove S := ⟨1,fun _ ht => ht.1⟩
  obtain ⟨η,hη,hηP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP)
  let t := min 1 η
  have ht : 0 < t := lt_min zero_lt_one hη
  have htS : t ∈ S := by
    refine ⟨min_le_left _ _,fun ε hε => ?_⟩
    apply hηP
    · rw [Real.dist_eq,sub_zero,abs_of_pos hε.1]
      exact hε.2.trans_le (min_le_right _ _)
    · exact hε.1
  refine ⟨sSup S,ht.trans_le (le_csSup hb htS),?_,?_⟩
  · refine ⟨csSup_le hne (fun _ hx => hx.1),fun ε hε => ?_⟩
    obtain ⟨t,ht,hεt⟩ := exists_lt_of_lt_csSup hne hε.2
    exact ht.2 ε ⟨hε.1,hεt⟩
  · exact fun _ ht => le_csSup hb ht

/-- Graph node MG-APP#eps1-choice, quantitative source specialization
: once the background gamma expansion
and the fixed positive error powers are supplied, choose the largest
threshold enforcing all three source clauses. Constants and the
background functions are fixed before epsilon and before this choice. -/
theorem mgApp_eps1_choice_of_inputs {uIn A C Cr β b : ℝ}
    (huIn : uIn < 0) (hA : 0 < A) (hβ : 0 < β) (hb : 0 < b)
    (g η : ℝ → ℝ)
    (P_future_noncollapsing_gamma_background_exterior :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        g ε = A * |Elem.uEps ε| ^ (-2 : ℝ) * (1 + η ε) ∧
        |η ε| ≤ C * |Elem.uEps ε| ^ β) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |Elem.uEps ε| < |uIn| ∧
        C * |Elem.uEps ε| ^ β ≤ 1/100 ∧
        Cr * |Elem.uEps ε| ^ b ≤ 1/100 ∧
        (2 : ℝ) ^ (ε*(2-ε)) * (g ε) ^ (-ε*(2-ε)) ≤ 129/1600} ε₁ := by
  have hu : Tendsto (fun ε : ℝ => |Elem.uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using (Elem.bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |Elem.uEps ε| < |uIn| :=
    hu.eventually (eventually_lt_nhds (abs_pos.mpr huIn.ne))
  have hpβ : Tendsto (fun ε : ℝ => |Elem.uEps ε| ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne'] using hu.rpow_const (Or.inr hβ.le)
  have hpb : Tendsto (fun ε : ℝ => |Elem.uEps ε| ^ b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hb.ne'] using hu.rpow_const (Or.inr hb.le)
  have h2lim : Tendsto (fun ε : ℝ => C * |Elem.uEps ε| ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpβ
  have h3lim : Tendsto (fun ε : ℝ => Cr * |Elem.uEps ε| ^ b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpb
  have h2 := h2lim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1/100 by norm_num))
  have h3 := h3lim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1/100 by norm_num))
  have h4 := mgApp_gamma_factor_eventually_of_error_bound hA hβ η
    (P_future_noncollapsing_gamma_background_exterior.mono (fun _ h => h.2))
  apply mgApp_eps1_largest_of_eventually
  filter_upwards [h1,h2,h3,h4,P_future_noncollapsing_gamma_background_exterior]
    with ε h1ε h2ε h3ε h4ε hgε
  exact ⟨h1ε,h2ε.le,h3ε.le,by simpa only [hgε.1] using h4ε⟩

/-- Graph node MG-APP#eps1-choice, actual
source errors: choose the largest threshold for all three clauses,
including the radius asymptotic's actual relative error. The two
unlanded background asymptotic exports are explicit hypotheses. -/
theorem mgApp_eps1_choice_source_of_inputs {n : ℕ} {Λ V0 uIn C Cr : ℝ}
    {rbg : ℝ × ℝ → ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0)
    (g er eg : ℝ → ℝ)
    (B0_IN51 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      CextO.forwardRadius rbg V0 ε = |Elem.uEps ε|/2 * (1+er ε) ∧
      |er ε| ≤ Cr * |Elem.uEps ε|^(Elem.b0c n^2+1))
    (P_future_noncollapsing_gamma_background_exterior : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      g ε =
          (4*(Elem.b0c n^2+2)/|Λ|) * |Elem.uEps ε|^(-2 : ℝ) * (1+eg ε) ∧
      |eg ε| ≤ C * |Elem.uEps ε|^(2-Elem.b0alpha n)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |Elem.uEps ε| < |uIn| ∧
        C * |Elem.uEps ε|^(2-Elem.b0alpha n) ≤ 1/100 ∧
        |er ε| ≤ 1/100 ∧
        (2 : ℝ)^(ε*(2-ε)) *
          (g ε)^(-ε*(2-ε)) ≤ 129/1600} ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁, Elem.uEps ε ∈ Ioo uIn 0 := by
  have hβ := (Elem.b0Par_two_sub_alpha n hn).2.1
  have hb : 0 < Elem.b0c n^2+1 := by positivity
  have hA : 0 < 4*(Elem.b0c n^2+2)/|Λ| := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  obtain ⟨t,ht,htg⟩ := mgApp_eps1_choice_of_inputs (Cr := Cr) (b := Elem.b0c n^2+1)
    huIn hA hβ hb g eg P_future_noncollapsing_gamma_background_exterior
  have hprefix : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 t :=
    (Ioo_mem_nhdsGT ht)
  have hsource : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Elem.uEps ε| < |uIn| ∧
      C * |Elem.uEps ε|^(2-Elem.b0alpha n) ≤ 1/100 ∧ |er ε| ≤ 1/100 ∧
      (2 : ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)) ≤ 129/1600 := by
    filter_upwards [hprefix,B0_IN51] with ε hε hRε
    have hh := htg.1.2 ε hε
    exact ⟨hh.1,hh.2.1,hRε.2.trans hh.2.2.1,hh.2.2.2⟩
  obtain ⟨ε₁,hε₁,hgreat⟩ := mgApp_eps1_largest_of_eventually _ hsource
  refine ⟨ε₁,hε₁,hgreat,fun ε hε => ?_⟩
  have hpos := Elem.uEps_neg hε.1
  have habs := (hgreat.1.2 ε hε).1
  rw [abs_of_neg hpos,abs_of_neg huIn] at habs
  exact ⟨by linarith only [habs],hpos⟩

end CriticalCollapse.Mgapp295
