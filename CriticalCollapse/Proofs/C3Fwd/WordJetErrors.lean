module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.GtCore148.HigherPatch

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GGGou2 GtCt14 GtCore148

/-- Graph node P53G-CONV, ordered error words (P52-GAPS L261–268):
every frozen derivative word preserves subtraction at exactly its
available classical order. -/
theorem p53gConv_word_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (w : List Bool) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D) (hg : ContDiffOn ℝ w.length g D) :
    EqOn (wordPartial D w (fun p => f p-g p))
      (fun p => wordPartial D w f p-wordPartial D w g p) D := by
  induction w with
  | nil => intro p hp; rfl
  | cons d w ih =>
    have hf0 : ContDiffOn ℝ w.length f D := hf.of_le (by norm_cast; simp)
    have hg0 : ContDiffOn ℝ w.length g D := hg.of_le (by norm_cast; simp)
    have hfw : ContDiffOn ℝ 1 (wordPartial D w f) D :=
      Gt10Ck.contDiffOn_wordPartial hD w 1 (by simpa only [List.length_cons,Nat.add_comm] using hf)
    have hgw : ContDiffOn ℝ 1 (wordPartial D w g) D :=
      Gt10Ck.contDiffOn_wordPartial hD w 1 (by simpa only [List.length_cons,Nat.add_comm] using hg)
    intro p hp
    cases d
    · change partialV D (wordPartial D w (fun p => f p-g p)) p = _
      rw [Calc.partialV_congr (ih hf0 hg0) hp]
      exact DoubleNull.partialV_sub (hD p hp) (hfw.differentiableOn one_ne_zero p hp)
        (hgw.differentiableOn one_ne_zero p hp)
    · change partialU D (wordPartial D w (fun p => f p-g p)) p = _
      rw [Calc.partialU_congr (ih hf0 hg0) hp]
      exact DoubleNull.partialU_sub (hD p hp) (hfw.differentiableOn one_ne_zero p hp)
        (hgw.differentiableOn one_ne_zero p hp)

/-- Graph node P53G-CONV, classical jet norm interpretation
(P52-GAPS L249,L268): a jet-distance estimate controls every actual
ordered coordinate-derivative difference through the stated order. -/
theorem p53gConv_word_error_of_jetDist {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {n : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) (hd : JetDist n D f g C)
    (w : List Bool) (hw : w.length ≤ n) {p : ℝ × ℝ} (hp : p ∈ D) :
    |wordPartial D w f p-wordPartial D w g p| ≤ C := by
  have hh := gt22_words_of_jetDist w (jetDist_sub hD hf hg hd) hw p hp
  rwa [p53gConv_word_sub hD w (hf.of_le (by exact_mod_cast hw))
    (hg.of_le (by exact_mod_cast hw)) hp] at hh

/-- Graph node P53G-CONV, pure-u error identification
(P52-GAPS L263–266): pure-u iterates of a difference are exactly the
differences of the actual pure-u iterates. -/
theorem p53gConv_u_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) :
    EqOn ((partialU D)^[j] (fun p => f p-g p))
      (fun p => ((partialU D)^[j] f) p-((partialU D)^[j] g) p) D := by
  have hh := p53gConv_word_sub hD (List.replicate j true)
    (by simpa only [List.length_replicate] using hf)
    (by simpa only [List.length_replicate] using hg)
  simpa only [gt22_word_replicate,Loc4b.pd,ite_true] using hh

/-- Graph node P53G-CONV, mixed source reduction
(P52-GAPS L261–262): removing one u and one V from a mixed word
reduces its bound to a lower jet of the wave forcing. This includes
all one-sided boundary derivatives of the closed carrier. -/
theorem p53gConv_mixed_word_bound {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {m : ℕ} {f H : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : ContDiffOn ℝ (m+2:ℕ) f D)
    (hbase : EqOn (partialU D (partialV D f)) H D)
    (hb : JetDist m D H (fun _ => 0) C)
    (w : List Bool) (hw : w.length ≤ m+2)
    (hu : 0 < w.count true) (hv : 0 < w.count false)
    {p : ℝ × ℝ} (hp : p ∈ D) : |wordPartial D w f p| ≤ C := by
  rw [formal_word_relation hD hcl hf hbase w hu hv hw hp]
  let a := w.count true-1
  let b := w.count false-1
  let v := List.replicate a true ++ List.replicate b false
  have hlen : v.length ≤ m := by
    have hc := word_counts w
    simp only [v,List.length_append,List.length_replicate,a,b]
    omega
  have he : wordPartial D v H = ((partialU D)^[a] ((partialV D)^[b] H)) := by
    rw [show v=List.replicate a true ++ List.replicate b false from rfl,
      gt22_word_append,gt22_word_replicate,gt22_word_replicate]
    rfl
  rw [← he]
  exact gt22_words_of_jetDist v hb hlen p hp

/-- Graph node P53G-CONV, difference equation in frozen carriers
(P52-GAPS L261–262): subtraction preserves the actual mixed equation.
Only C2 regularity is needed for the derivative identity. -/
theorem p53gConv_mixed_difference_equation {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {f g H K : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (he : EqOn (partialU D (partialV D f)) H D)
    (hgEq : EqOn (partialU D (partialV D g)) K D) :
    EqOn (partialU D (partialV D (fun p => f p-g p))) (fun p => H p-K p) D := by
  have hv : EqOn (partialV D (fun p => f p-g p))
      (fun p => partialV D f p-partialV D g p) D :=
    fun p hp => DoubleNull.partialV_sub (hD p hp)
      (hf.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)
  intro p hp
  rw [Calc.partialU_congr hv hp,DoubleNull.partialU_sub (hD p hp)
    ((Calc.contDiffOn_partialV hD hf).differentiableOn one_ne_zero p hp)
    ((Calc.contDiffOn_partialV hD hg).differentiableOn one_ne_zero p hp),he hp,hgEq hp]

end CriticalCollapse.C3Fwd
