module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderPastAssembly
public import CriticalCollapse.Proofs.RrChainC.StripBootstrapCutoff
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3, used by §2.10):
the five zeroth-order estimates on an arbitrary available backward-past
test set inside an ambient source domain have one coefficient and one radius cutoff. Only the
available vertical segment is integrated. The coefficient and cutoff
precede the terminal scale, strip, fields and logarithmic errors; they
are independent of all bootstrap constants. No derivative or regularity of the test set is assumed. The width-power bound and
incoming data are numerical analysis inputs here, not fragmentary
hypotheses named after graph predecessors. -/
theorem strip2Z0_pastTestSet {a m A B Λ : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 ≤ m) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ {T uIn W : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ 1 →
      W^(m+1) ≤ B*T^(a+2) →
      ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {ga va : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 2 Λ D Ω r φ → S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
        (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
        S ⊆ closure (interior D) →
        (∀ p ∈ S, 0 < partialV D r p) →
        (∀ p ∈ S,
          (|p.1|^(a+2)+|p.2|^m)/A ≤ va p ∧ va p ≤ A*(|p.1|^(a+2)+|p.2|^m) ∧
          |p.1|^a/(A*(|p.1|^(a+2)+|p.2|^m)) ≤ ga p ∧
          ga p ≤ A*|p.1|^a/(|p.1|^(a+2)+|p.2|^m)) →
        (∀ p ∈ S,
          |Real.log ((Ω p/partialV D r p)/ga p)| ≤ 1/2 ∧
          |Real.log (partialV D r p/va p)| ≤ 1/2) →
        (∀ s, (s,-W) ∈ S →
          |r (s,-W)-|s|/2| ≤ A*|s|^(a+2) ∧
          |partialU D r (s,-W)+1/2| ≤ A*|s|^2) →
        ∀ p ∈ S,
          (|p.1|^(a+2)+|p.2|^m)/(2*A) ≤ partialV D r p ∧
          partialV D r p ≤ C*(|p.1|^(a+2)+|p.2|^m) ∧
          ga p/2 ≤ Ω p/partialV D r p ∧ Ω p/partialV D r p ≤ 2*ga p ∧
          |p.1|^a/(4*A^2) ≤ Ω p ∧ |Ω p| ≤ C*|p.1|^a ∧
          |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
          |partialU D r p+1/2| ≤ C*|p.1|^(a+1) ∧
          Ω p/partialV D r p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) := by
  let CR := 2*A*(2+B)
  let CU := A+|Λ|/2*(4*A^2)*(1/2+CR)
  let C := 1+2*A+4*A^2+CR+CU
  have hAp : 0 < A := by linarith
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  have hCU : 0 ≤ CU := by dsimp [CU]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg A]
  have hCv : 2*A ≤ C := by dsimp [C]; linarith [sq_nonneg A]
  have hCo : 4*A^2 ≤ C := by dsimp [C]; linarith
  have hCr : CR ≤ C := by dsimp [C]; linarith [sq_nonneg A]
  have hCu : CU ≤ C := by dsimp [C]; linarith [sq_nonneg A]
  obtain ⟨U0,hU0,hU01,Hsmall⟩ := strip2B_uniformRemainders
    (fun _ : Unit => CR) (fun _ => a+1) (fun _ => by linarith)
    (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨C,hC1,U0,hU0,hU01,?_⟩
  intro T uIn W hT huIn hW hW1 hWP D S Ω r φ ga va hsol hSD hS hpast hcl hrV happrox herrors hdatum p hp
  have hsp := hS hp
  have hp0 : p.1 < 0 := hsp.2.1.trans_lt (neg_neg_of_pos hT)
  have hU : 0 < |p.1| := abs_pos.mpr hp0.ne
  have hTU : T ≤ |p.1| := by rw [abs_of_neg hp0]; linarith only [hsp.2.1]
  have hUU : |p.1| ≤ U0 := by rw [abs_of_neg hp0]; linarith only [huIn,hsp.1]
  have hseg (v : ℝ) (hv : v ∈ Icc (-W) p.2) : (p.1,v) ∈ S :=
    hpast p hp ⟨⟨le_rfl,hsp.2.1⟩,hv⟩
  have hwidth : |-W|^(m+1) ≤ B*|p.1|^(a+2) := by
    rw [abs_neg,abs_of_pos hW]
    exact hWP.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT.le hTU (by linarith)) hB)
  have H := strip2Z0_pastBootstrapSegment (u := p.1) (U := |p.1|)
    (VEnd := -W) (VTop := p.2) (gammaA := fun v => ga (p.1,v))
    (rvA := fun v => va (p.1,v)) hsol hA hB hU (hUU.trans hU01) ha ha1 hm
    (by simpa only [abs_neg,abs_of_pos hW] using hW1) hsp.2.2.2 hwidth
    (fun v hv => hSD (hseg v hv)) (fun v hv => hcl (hseg v hv))
    (fun v hv => hrV _ (hseg v hv))
    (fun v hv => happrox _ (hseg v hv))
    (fun v hv => herrors _ (hseg v hv))
    (hdatum p.1 (hseg (-W) ⟨le_rfl,hsp.2.2.1⟩)) p.2 ⟨hsp.2.2.1,le_rfl⟩
  obtain ⟨hv0,hv1,hg0,hg1,ho0,ho1,hr,hu⟩ := H
  have hsmall : CR*|p.1|^(a+2) ≤ |p.1|/4 := by
    have hh := Hsmall |p.1| ⟨hU.le,hUU⟩ ()
    calc
      _ = (CR*|p.1|^(a+1))*|p.1| := by
        rw [show a+2 = (a+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]; ring
      _ ≤ (1/4)*|p.1| := mul_le_mul_of_nonneg_right hh hU.le
      _ = _ := by ring
  have hrlo : |p.1|/4 ≤ r p := by
    have hh := hr.trans hsmall
    linarith only [neg_abs_le (r p-|p.1|/2),hh]
  have hga : ga p ≤ A*|p.1|^(-2 : ℝ) := by
    apply (happrox p hp).2.2.2.trans
    have hden : 0 < |p.1|^(a+2) := Real.rpow_pos_of_pos hU _
    calc
      _ ≤ A*|p.1|^a/(|p.1|^(a+2)) :=
        div_le_div_of_nonneg_left (by positivity) hden (le_add_of_nonneg_right (by positivity))
      _ = A*|p.1|^(-2 : ℝ) := by
        rw [mul_div_assoc,← Real.rpow_sub hU]
        congr 2
        ring
  have hgam : Ω p/partialV D r p ≤ (2*A)*|p.1|^(-2 : ℝ) :=
    hg1.trans (by linarith only [hga])
  exact ⟨hv0,hv1.trans (mul_le_mul_of_nonneg_right hCv (by positivity)),hg0,hg1,ho0,
    (by rw [abs_of_pos (hsol.2.2.2.2.2.1 p (hSD hp))]; exact ho1.trans (mul_le_mul_of_nonneg_right hCo (by positivity))),
    hrlo,hr.trans (mul_le_mul_of_nonneg_right hCr (by positivity)),
    hu.trans (mul_le_mul_of_nonneg_right hCu (by positivity)),
    hgam.trans (mul_le_mul_of_nonneg_right hCv (by positivity)),
    hga.trans (mul_le_mul_of_nonneg_right (show A ≤ C by linarith only [hCv,hAp]) (by positivity))⟩

end CriticalCollapse.RrChainC
