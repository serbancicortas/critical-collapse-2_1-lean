module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277

/-- The 48 distinct exponent triples (a,b,c) in U^a |V|^b W^c from
,52–63 and Appendix A (Part B): the thirteen
products of the commuted source after H4-MIX, with the printed Region II
bounds multiplied out and repeated monomials removed. -/
noncomputable def h4RiiMonomials (n : ℝ) : List (ℝ × ℝ × ℝ) :=
  [(((-10*n^2 + 6*n - 1)/(4*n^2)), (4*n - 4), (0)),
   (((-14*n^2 + 6*n - 1)/(4*n^2)), (6*n - 4), (0)),
   (((-18*n^2 + 6*n - 1)/(4*n^2)), (8*n - 4), (0)),
   (((-3*n - 1)/(2*n)), (6*n - 3), (0)),
   (((-6*n^2 + 6*n - 1)/(4*n^2)), (n - 3), (0)),
   (((-n - 1)/(2*n)), (4*n - 3), (0)),
   (((-n - 1)/(2*n)), (5*n - 3), (-1/2)),
   (((-n - 1/2)/n), (5*n - 3), (0)),
   (((-n^2/2 + n - 1/4)/n^2), (4*n - 3), (0)),
   (((-n^2/2 + n - 1/4)/n^2), (5*n - 3), (-1/2)),
   (((10*n^2 + 2*n - 1)/(4*n^2)), (2*n - 2), (0)),
   (((10*n^2 + 2*n - 1)/(4*n^2)), (3*n - 2), (-1/2)),
   (((11*n - 3)/(2*n)), (n - 1), (-1/2)),
   (((14*n^2 + 2*n - 1)/(4*n^2)), (2*n - 2), (-1)),
   (((14*n^2 + 2*n - 1)/(4*n^2)), (n - 2), (-1/2)),
   (((3*n - 1)/(2*n)), (n - 2), (-1/2)),
   (((30*n^2 - 2*n - 1)/(4*n^2)), (0), (0)),
   (((6*n^2 + 2*n - 1)/(4*n^2)), (4*n - 2), (0)),
   (((n - 1)/(2*n)), (2*n - 3), (0)),
   (((n - 1)/(2*n)), (3*n - 3), (-1/2)),
   (((n - 1/2)/n), (2*n - 3), (-1/2)),
   (((n - 1/2)/n), (n - 3), (0)),
   (((n^2/2 + n - 1/4)/n^2), (2*n - 3), (0)),
   (((n^2/2 + n - 1/4)/n^2), (3*n - 3), (-1/2)),
   ((-1/(2*n)), (3*n - 3), (0)),
   ((-1/(2*n)), (4*n - 3), (-1/2)),
   ((-2), (3*n - 4), (0)),
   ((-3), (5*n - 4), (0)),
   ((-3/2 + 1/n - 1/(4*n^2)), (6*n - 3), (0)),
   ((-3/2), (n - 3), (0)),
   ((-4), (7*n - 4), (0)),
   ((-5/2), (4*n - 4), (0)),
   ((-7/2), (6*n - 4), (0)),
   ((-9/2), (8*n - 4), (0)),
   ((11/2 - 1/(4*n^2)), (n - 1), (-1/2)),
   ((15/2 - 2/n), (0), (0)),
   ((2 - 1/n), (3*n - 2), (0)),
   ((3 - 1/n), (2*n - 2), (-1/2)),
   ((3 - 1/n), (n - 2), (0)),
   ((3*(3*n - 1)/(2*n)), (2*n - 1), (0)),
   ((3/2 + 1/n - 1/(4*n^2)), (n - 2), (-1/2)),
   ((3/2 - 1/n), (4*n - 2), (0)),
   ((5 - 3/(2*n)), (n - 1), (0)),
   ((5/2 - 1/n), (2*n - 2), (0)),
   ((5/2 - 1/n), (3*n - 2), (-1/2)),
   ((7/2 - 1/n), (2*n - 2), (-1)),
   ((7/2 - 1/n), (n - 2), (-1/2)),
   ((9/2 - 1/(4*n^2)), (2*n - 1), (0))]

/-- The fixed-u V exponent after integrating a source monomial in U;
: gamma=4n^2/(6n-1), with the upper-end branch
when a+1>0 and the lower-end branch when a+1<0. -/
noncomputable def h4RiiIntegratedExponent (n : ℝ) (m : ℝ × ℝ × ℝ) : ℝ :=
  if 0 < m.1+1 then m.2.1+(4*n^2/(6*n-1))*m.2.2
  else m.2.1+(4*n^2/(6*n-1))*(m.2.2+m.1+1)

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 1/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_0 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [(((-10*n^2 + 6*n - 1)/(4*n^2)), (4*n - 4), (0)),(((-14*n^2 + 6*n - 1)/(4*n^2)), (6*n - 4), (0)),(((-18*n^2 + 6*n - 1)/(4*n^2)), (8*n - 4), (0)),(((-3*n - 1)/(2*n)), (6*n - 3), (0)),(((-6*n^2 + 6*n - 1)/(4*n^2)), (n - 3), (0)),(((-n - 1)/(2*n)), (4*n - 3), (0)),(((-n - 1)/(2*n)), (5*n - 3), (-1/2)),(((-n - 1/2)/n), (5*n - 3), (0))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (-(((-10*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (6*(n-4)^2 + 42*(n-4) + 73)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-10*n^2 + 6*n - 1)/(4*n^2))+1) := by rw [he]; positivity
    have ha : (((-10*n^2 + 6*n - 1)/(4*n^2))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-10*n^2 + 6*n - 1)/(4*n^2))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((4*n - 4)+(4*n^2/(6*n-1))*((0)+((-10*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (18*(n-4)^2 + 122*(n-4) + 203)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-(((-14*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (10*(n-4)^2 + 74*(n-4) + 137)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-14*n^2 + 6*n - 1)/(4*n^2))+1) := by rw [he]; positivity
    have ha : (((-14*n^2 + 6*n - 1)/(4*n^2))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-14*n^2 + 6*n - 1)/(4*n^2))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((6*n - 4)+(4*n^2/(6*n-1))*((0)+((-14*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (26*(n-4)^2 + 184*(n-4) + 323)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-(((-18*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (14*(n-4)^2 + 106*(n-4) + 201)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-18*n^2 + 6*n - 1)/(4*n^2))+1) := by rw [he]; positivity
    have ha : (((-18*n^2 + 6*n - 1)/(4*n^2))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-18*n^2 + 6*n - 1)/(4*n^2))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((8*n - 4)+(4*n^2/(6*n-1))*((0)+((-18*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (34*(n-4)^2 + 246*(n-4) + 443)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-(((-3*n - 1)/(2*n))+1) : ℝ) = ((n-4) + 5)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-3*n - 1)/(2*n))+1) := by rw [he]; positivity
    have ha : (((-3*n - 1)/(2*n))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-3*n - 1)/(2*n))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((6*n - 3)+(4*n^2/(6*n-1))*((0)+((-3*n - 1)/(2*n))+1) : ℝ) = (34*(n-4)^2 + 246*(n-4) + 443)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-(((-6*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (2*(n-4)^2 + 10*(n-4) + 9)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-6*n^2 + 6*n - 1)/(4*n^2))+1) := by rw [he]; positivity
    have ha : (((-6*n^2 + 6*n - 1)/(4*n^2))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-6*n^2 + 6*n - 1)/(4*n^2))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((n - 3)+(4*n^2/(6*n-1))*((0)+((-6*n^2 + 6*n - 1)/(4*n^2))+1) : ℝ) = (4*(n-4)^2 + 19*(n-4) + 14)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((-n - 1)/(2*n))+1 : ℝ) = ((n-4) + 3)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((-n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((-n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((4*n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = (4*(n-4) + 13)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((-n - 1)/(2*n))+1 : ℝ) = ((n-4) + 3)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((-n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((-n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((5*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (28*(n-4)^2 + 201*(n-4) + 359)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-(((-n - 1/2)/n)+1) : ℝ) = (1)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -(((-n - 1/2)/n)+1) := by rw [he]; positivity
    have ha : (((-n - 1/2)/n)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < ((-n - 1/2)/n)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((5*n - 3)+(4*n^2/(6*n-1))*((0)+((-n - 1/2)/n)+1) : ℝ) = (30*(n-4)^2 + 215*(n-4) + 383)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 2/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_1 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [(((-n^2/2 + n - 1/4)/n^2), (4*n - 3), (0)),(((-n^2/2 + n - 1/4)/n^2), (5*n - 3), (-1/2)),(((10*n^2 + 2*n - 1)/(4*n^2)), (2*n - 2), (0)),(((10*n^2 + 2*n - 1)/(4*n^2)), (3*n - 2), (-1/2)),(((11*n - 3)/(2*n)), (n - 1), (-1/2)),(((14*n^2 + 2*n - 1)/(4*n^2)), (2*n - 2), (-1)),(((14*n^2 + 2*n - 1)/(4*n^2)), (n - 2), (-1/2)),(((3*n - 1)/(2*n)), (n - 2), (-1/2))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (((-n^2/2 + n - 1/4)/n^2)+1 : ℝ) = (2*(n-4)^2 + 20*(n-4) + 47)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((-n^2/2 + n - 1/4)/n^2)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((-n^2/2 + n - 1/4)/n^2)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((4*n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = (4*(n-4) + 13)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((-n^2/2 + n - 1/4)/n^2)+1 : ℝ) = (2*(n-4)^2 + 20*(n-4) + 47)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((-n^2/2 + n - 1/4)/n^2)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((-n^2/2 + n - 1/4)/n^2)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((5*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (28*(n-4)^2 + 201*(n-4) + 359)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((10*n^2 + 2*n - 1)/(4*n^2))+1 : ℝ) = (14*(n-4)^2 + 114*(n-4) + 231)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((10*n^2 + 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((10*n^2 + 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 6)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((10*n^2 + 2*n - 1)/(4*n^2))+1 : ℝ) = (14*(n-4)^2 + 114*(n-4) + 231)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((10*n^2 + 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((10*n^2 + 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (16*(n-4)^2 + 113*(n-4) + 198)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((11*n - 3)/(2*n))+1 : ℝ) = (13*(n-4) + 49)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((11*n - 3)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((11*n - 3)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 1)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 25*(n-4) + 37)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((14*n^2 + 2*n - 1)/(4*n^2))+1 : ℝ) = (18*(n-4)^2 + 146*(n-4) + 295)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((14*n^2 + 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((14*n^2 + 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 2)+(4*n^2/(6*n-1))*(-1) : ℝ) = (8*(n-4)^2 + 50*(n-4) + 74)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((14*n^2 + 2*n - 1)/(4*n^2))+1 : ℝ) = (18*(n-4)^2 + 146*(n-4) + 295)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((14*n^2 + 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((14*n^2 + 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 19*(n-4) + 14)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((3*n - 1)/(2*n))+1 : ℝ) = (5*(n-4) + 19)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((3*n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((3*n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 19*(n-4) + 14)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 3/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_2 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [(((30*n^2 - 2*n - 1)/(4*n^2)), (0), (0)),(((6*n^2 + 2*n - 1)/(4*n^2)), (4*n - 2), (0)),(((n - 1)/(2*n)), (2*n - 3), (0)),(((n - 1)/(2*n)), (3*n - 3), (-1/2)),(((n - 1/2)/n), (2*n - 3), (-1/2)),(((n - 1/2)/n), (n - 3), (0)),(((n^2/2 + n - 1/4)/n^2), (2*n - 3), (0)),(((n^2/2 + n - 1/4)/n^2), (3*n - 3), (-1/2))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (((30*n^2 - 2*n - 1)/(4*n^2))+1 : ℝ) = (34*(n-4)^2 + 270*(n-4) + 535)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((30*n^2 - 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((30*n^2 - 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((0)+(4*n^2/(6*n-1))*(0) : ℝ) = (0)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((6*n^2 + 2*n - 1)/(4*n^2))+1 : ℝ) = (10*(n-4)^2 + 82*(n-4) + 167)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((6*n^2 + 2*n - 1)/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((6*n^2 + 2*n - 1)/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((4*n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = (4*(n-4) + 14)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((n - 1)/(2*n))+1 : ℝ) = (3*(n-4) + 11)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 5)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((n - 1)/(2*n))+1 : ℝ) = (3*(n-4) + 11)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (16*(n-4)^2 + 107*(n-4) + 175)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((n - 1/2)/n)+1 : ℝ) = (4*(n-4) + 15)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n - 1/2)/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n - 1/2)/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (10*(n-4)^2 + 60*(n-4) + 83)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (((n - 1/2)/n)+1 : ℝ) = (4*(n-4) + 15)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n - 1/2)/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n - 1/2)/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = ((n-4) + 1)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((n^2/2 + n - 1/4)/n^2)+1 : ℝ) = (6*(n-4)^2 + 52*(n-4) + 111)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n^2/2 + n - 1/4)/n^2)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n^2/2 + n - 1/4)/n^2)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 5)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : (((n^2/2 + n - 1/4)/n^2)+1 : ℝ) = (6*(n-4)^2 + 52*(n-4) + 111)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < ((n^2/2 + n - 1/4)/n^2)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < ((n^2/2 + n - 1/4)/n^2)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (16*(n-4)^2 + 107*(n-4) + 175)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 4/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_3 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [((-1/(2*n)), (3*n - 3), (0)),((-1/(2*n)), (4*n - 3), (-1/2)),((-2), (3*n - 4), (0)),((-3), (5*n - 4), (0)),((-3/2 + 1/n - 1/(4*n^2)), (6*n - 3), (0)),((-3/2), (n - 3), (0)),((-4), (7*n - 4), (0)),((-5/2), (4*n - 4), (0))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : ((-1/(2*n))+1 : ℝ) = (2*(n-4) + 7)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (-1/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (-1/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 3)+(4*n^2/(6*n-1))*(0) : ℝ) = (3*(n-4) + 9)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((-1/(2*n))+1 : ℝ) = (2*(n-4) + 7)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (-1/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (-1/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((4*n - 3)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (22*(n-4)^2 + 154*(n-4) + 267)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-2)+1) : ℝ) = (1)/(1) := by
      norm_num
    have ha0 : (0:ℝ) < -((-2)+1) := by rw [he]; positivity
    have ha : ((-2)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-2)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((3*n - 4)+(4*n^2/(6*n-1))*((0)+(-2)+1) : ℝ) = (14*(n-4)^2 + 85*(n-4) + 120)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-3)+1) : ℝ) = (2)/(1) := by
      norm_num
    have ha0 : (0:ℝ) < -((-3)+1) := by rw [he]; positivity
    have ha : ((-3)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-3)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((5*n - 4)+(4*n^2/(6*n-1))*((0)+(-3)+1) : ℝ) = (22*(n-4)^2 + 147*(n-4) + 240)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-3/2 + 1/n - 1/(4*n^2))+1) : ℝ) = (2*(n-4)^2 + 12*(n-4) + 17)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < -((-3/2 + 1/n - 1/(4*n^2))+1) := by rw [he]; positivity
    have ha : ((-3/2 + 1/n - 1/(4*n^2))+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-3/2 + 1/n - 1/(4*n^2))+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((6*n - 3)+(4*n^2/(6*n-1))*((0)+(-3/2 + 1/n - 1/(4*n^2))+1) : ℝ) = (34*(n-4)^2 + 252*(n-4) + 466)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-3/2)+1) : ℝ) = (1)/(2) := by
      norm_num
    have ha0 : (0:ℝ) < -((-3/2)+1) := by rw [he]; positivity
    have ha : ((-3/2)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    right
    norm_num
  · have he : (-((-4)+1) : ℝ) = (3)/(1) := by
      norm_num
    have ha0 : (0:ℝ) < -((-4)+1) := by rw [he]; positivity
    have ha : ((-4)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-4)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((7*n - 4)+(4*n^2/(6*n-1))*((0)+(-4)+1) : ℝ) = (30*(n-4)^2 + 209*(n-4) + 360)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-5/2)+1) : ℝ) = (3)/(2) := by
      norm_num
    have ha0 : (0:ℝ) < -((-5/2)+1) := by rw [he]; positivity
    have ha : ((-5/2)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-5/2)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((4*n - 4)+(4*n^2/(6*n-1))*((0)+(-5/2)+1) : ℝ) = (18*(n-4)^2 + 116*(n-4) + 180)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 5/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_4 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [((-7/2), (6*n - 4), (0)),((-9/2), (8*n - 4), (0)),((11/2 - 1/(4*n^2)), (n - 1), (-1/2)),((15/2 - 2/n), (0), (0)),((2 - 1/n), (3*n - 2), (0)),((3 - 1/n), (2*n - 2), (-1/2)),((3 - 1/n), (n - 2), (0)),((3*(3*n - 1)/(2*n)), (2*n - 1), (0))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (-((-7/2)+1) : ℝ) = (5)/(2) := by
      norm_num
    have ha0 : (0:ℝ) < -((-7/2)+1) := by rw [he]; positivity
    have ha : ((-7/2)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-7/2)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((6*n - 4)+(4*n^2/(6*n-1))*((0)+(-7/2)+1) : ℝ) = (26*(n-4)^2 + 178*(n-4) + 300)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : (-((-9/2)+1) : ℝ) = (7)/(2) := by
      norm_num
    have ha0 : (0:ℝ) < -((-9/2)+1) := by rw [he]; positivity
    have ha : ((-9/2)+1 : ℝ) < 0 := by linarith only [ha0]
    refine ⟨ha.ne,?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    have hnot : ¬(0:ℝ) < (-9/2)+1 := not_lt_of_ge ha.le
    simp only [hnot,ite_false]
    have he' : ((8*n - 4)+(4*n^2/(6*n-1))*((0)+(-9/2)+1) : ℝ) = (34*(n-4)^2 + 240*(n-4) + 420)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((11/2 - 1/(4*n^2))+1 : ℝ) = (26*(n-4)^2 + 208*(n-4) + 415)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (11/2 - 1/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (11/2 - 1/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 1)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 25*(n-4) + 37)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((15/2 - 2/n)+1 : ℝ) = (17*(n-4) + 64)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (15/2 - 2/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (15/2 - 2/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((0)+(4*n^2/(6*n-1))*(0) : ℝ) = (0)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((2 - 1/n)+1 : ℝ) = (3*(n-4) + 11)/(n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = (3*(n-4) + 10)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((3 - 1/n)+1 : ℝ) = (4*(n-4) + 15)/(n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (3 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (3 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (10*(n-4)^2 + 66*(n-4) + 106)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((3 - 1/n)+1 : ℝ) = (4*(n-4) + 15)/(n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (3 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (3 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = ((n-4) + 2)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((3*(3*n - 1)/(2*n))+1 : ℝ) = (11*(n-4) + 41)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (3*(3*n - 1)/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (3*(3*n - 1)/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 1)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 7)/(1) := by
      ring_nf
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, arithmetic certificate 6/6
(Appendix A): eight source monomials have no
logarithmic case; every integrated exponent is nonnegative except the
source's distinguished (-3/2,n-3,0) monomial. Valid for all real n>=4. -/
theorem h4Rii_certificate_5 {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ [((3/2 + 1/n - 1/(4*n^2)), (n - 2), (-1/2)),((3/2 - 1/n), (4*n - 2), (0)),((5 - 3/(2*n)), (n - 1), (0)),((5/2 - 1/n), (2*n - 2), (0)),((5/2 - 1/n), (3*n - 2), (-1/2)),((7/2 - 1/n), (2*n - 2), (-1)),((7/2 - 1/n), (n - 2), (-1/2)),((9/2 - 1/(4*n^2)), (2*n - 1), (0))],
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hd : 0 < 6*n-1 := by linarith only [hn]
  have hz : 0 ≤ n-4 := by linarith only [hn]
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : ((3/2 + 1/n - 1/(4*n^2))+1 : ℝ) = (10*(n-4)^2 + 84*(n-4) + 175)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (3/2 + 1/n - 1/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (3/2 + 1/n - 1/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 19*(n-4) + 14)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((3/2 - 1/n)+1 : ℝ) = (5*(n-4) + 18)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (3/2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (3/2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((4*n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = (4*(n-4) + 14)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((5 - 3/(2*n))+1 : ℝ) = (12*(n-4) + 45)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (5 - 3/(2*n))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (5 - 3/(2*n))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 1)+(4*n^2/(6*n-1))*(0) : ℝ) = ((n-4) + 3)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((5/2 - 1/n)+1 : ℝ) = (7*(n-4) + 26)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (5/2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (5/2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 2)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 6)/(1) := by
      ring_nf
    rw [he']
    positivity
  · have he : ((5/2 - 1/n)+1 : ℝ) = (7*(n-4) + 26)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (5/2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (5/2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((3*n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (16*(n-4)^2 + 113*(n-4) + 198)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((7/2 - 1/n)+1 : ℝ) = (9*(n-4) + 34)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (7/2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (7/2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 2)+(4*n^2/(6*n-1))*(-1) : ℝ) = (8*(n-4)^2 + 50*(n-4) + 74)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((7/2 - 1/n)+1 : ℝ) = (9*(n-4) + 34)/(2*n) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (7/2 - 1/n)+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (7/2 - 1/n)+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((n - 2)+(4*n^2/(6*n-1))*(-1/2) : ℝ) = (4*(n-4)^2 + 19*(n-4) + 14)/(6*n - 1) := by
      ring_nf
      all_goals field_simp [hn0.ne',show -1+n*6 ≠ 0 by linarith only [hn]]
      all_goals ring
    rw [he']
    positivity
  · have he : ((9/2 - 1/(4*n^2))+1 : ℝ) = (22*(n-4)^2 + 176*(n-4) + 351)/(4*n^2) := by
      field_simp [hn0.ne',hd.ne']
      ring
    have ha0 : (0:ℝ) < (9/2 - 1/(4*n^2))+1 := by rw [he]; positivity
    have ha : (0:ℝ) < (9/2 - 1/(4*n^2))+1 := ha0
    refine ⟨ha.ne',?_⟩
    left
    dsimp only [h4RiiIntegratedExponent]
    simp only [ha,ite_true]
    have he' : ((2*n - 1)+(4*n^2/(6*n-1))*(0) : ℝ) = (2*(n-4) + 7)/(1) := by
      ring_nf
    rw [he']
    positivity

/-- Graph node H4-RII#exponent-bookkeeping, all-real-n certificate
: all 48 distinct monomial triples of the 114
product rows avoid a=-1. Every other integrated exponent is nonnegative;
the sole possible exceptional triple is (-3/2,n-3,0). This theorem is the
arithmetic part; the PDE monomial bounds and their integral assembly
are separate obligations. -/
theorem h4Rii_monomials_certificate {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ h4RiiMonomials n,
      m.1+1 ≠ 0 ∧ (0 ≤ h4RiiIntegratedExponent n m ∨ m=(-(3/2),n-3,0)) := by
  intro m hm
  simp only [h4RiiMonomials,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals solve
    | apply h4Rii_certificate_0 hn; simp
    | apply h4Rii_certificate_1 hn; simp
    | apply h4Rii_certificate_2 hn; simp
    | apply h4Rii_certificate_3 hn; simp
    | apply h4Rii_certificate_4 hn; simp
    | apply h4Rii_certificate_5 hn; simp

end CriticalCollapse.Upg277
