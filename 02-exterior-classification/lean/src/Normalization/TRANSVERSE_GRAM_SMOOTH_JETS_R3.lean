import TOD2_NORM_TRANSVERSE_GRAM_ROOT_CLOSENESS_R5
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! The positive inverse Gram root and its inverse are smooth
on one actual region; a compact fixed cube gives uniform
first derivative bounds. No differentiation of an eigenbasis
or radius-dependent choice of diagonalizing map is needed. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2150000

abbrev NormGramCoordinates := ℝ×ℝ×ℝ
def normGramCube : Set NormGramCoordinates := Metric.closedBall (1,0,1) (1/8)
def normGramPositiveRootAt (x : NormGramCoordinates) := normTransverseGramRoot x.1 x.2.1 x.2.2
def normGramPositiveInverseRootAt (x : NormGramCoordinates) :=
  normTransverseGramInverseRoot x.1 x.2.1 x.2.2

theorem norm_gram_cube_component_box (x : NormGramCoordinates) (hx : x∈normGramCube) :
    |x.1-1|≤1/8 ∧ |x.2.1|≤1/8 ∧ |x.2.2-1|≤1/8 := by
  have h : ‖x-(1,0,1)‖≤1/8 := (Metric.mem_closedBall.mp hx)
    |> fun p=>by simpa only [dist_eq_norm] using p
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_zero,max_le_iff] at h
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem norm_gram_root_pair_CTop (x : NormGramCoordinates)
    (hA : 0<x.1) (hC : 0<x.2.2) (hD : 0<x.1*x.2.2-x.2.1^2) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y=>normGramPositiveRootAt y i j) x ∧
    ContDiffAt ℝ ∞ (fun y=>normGramPositiveInverseRootAt y i j) x := by
  let s := fun y:NormGramCoordinates=>normTransverseGramDiscriminant y.1 y.2.1 y.2.2
  let t := fun y:NormGramCoordinates=>normTransverseGramTraceRoot y.1 y.2.1 y.2.2
  have as₀ : ContDiffAt ℝ ∞ (fun y:NormGramCoordinates=>y.1) x := contDiffAt_fst
  have cs₀ : ContDiffAt ℝ ∞ (fun y:NormGramCoordinates=>y.2.2) x :=
    contDiffAt_snd.comp x contDiffAt_snd
  have bs₀ : ContDiffAt ℝ ∞ (fun y:NormGramCoordinates=>y.2.1) x :=
    contDiffAt_fst.comp x contDiffAt_snd
  have w := (as₀.mul cs₀).sub (bs₀.pow 2)
  have ss : ContDiffAt ℝ ∞ s x := w.sqrt hD.ne'
  have s0 : 0<s x := Real.sqrt_pos.mpr hD
  have q : 0<x.1+x.2.2+2*s x := by positivity
  have tt : ContDiffAt ℝ ∞ t x := ((as₀.add cs₀).add (contDiffAt_const.mul ss)).sqrt q.ne'
  have t0 : 0<t x := Real.sqrt_pos.mpr q
  have tinv : ContDiffAt ℝ ∞ (fun y=> (t y)⁻¹) x := tt.inv t0.ne'
  have stinv : ContDiffAt ℝ ∞ (fun y=> (s y*t y)⁻¹) x := (ss.mul tt).inv (mul_pos s0 t0).ne'
  fin_cases i <;> fin_cases j
  · exact ⟨tinv.mul (as₀.add ss),stinv.mul (cs₀.add ss)⟩
  · exact ⟨tinv.mul bs₀,stinv.mul bs₀.neg⟩
  · exact ⟨tinv.mul bs₀,stinv.mul bs₀.neg⟩
  · exact ⟨tinv.mul (cs₀.add ss),stinv.mul (as₀.add ss)⟩

theorem norm_gram_cube_uniform_actual_derivatives :
    ∃C:ℝ,0<C ∧ ∀x∈normGramCube,∀i j:Fin 2,
      ‖fderiv ℝ (fun y=>normGramPositiveRootAt y i j) x‖≤C ∧
      ‖fderiv ℝ (fun y=>normGramPositiveInverseRootAt y i j) x‖≤C := by
  let R := fun i j (x:NormGramCoordinates)=>‖fderiv ℝ (fun y=>normGramPositiveRootAt y i j) x‖
  let M := fun i j (x:NormGramCoordinates)=>‖fderiv ℝ (fun y=>normGramPositiveInverseRootAt y i j) x‖
  let D := fun x:NormGramCoordinates=>∑i:Fin 2,∑j:Fin 2,(R i j x+M i j x)
  have smooth (x : NormGramCoordinates) (hx : x∈normGramCube) (i j : Fin 2) :
      ContDiffAt ℝ ∞ (fun y=>normGramPositiveRootAt y i j) x ∧
      ContDiffAt ℝ ∞ (fun y=>normGramPositiveInverseRootAt y i j) x := by
    obtain ⟨a,b,c⟩ := norm_gram_cube_component_box x hx
    obtain ⟨A,C,d,_⟩ := norm_transverse_gram_inverse_root_uniform_close x.1 x.2.1 x.2.2 (1/8)
      (by norm_num) le_rfl a b c
    exact norm_gram_root_pair_CTop x A C d i j
  have conR (i j : Fin 2) : ContinuousOn (R i j) normGramCube := by
    intro x hx
    exact (((smooth x hx i j).1.fderiv_right (m:=1) (by simp)).continuousAt.norm).continuousWithinAt
  have conM (i j : Fin 2) : ContinuousOn (M i j) normGramCube := by
    intro x hx
    exact (((smooth x hx i j).2.fderiv_right (m:=1) (by simp)).continuousAt.norm).continuousWithinAt
  have C : ContinuousOn D normGramCube := by
    unfold D
    refine continuousOn_finsetSum Finset.univ (fun i _=>?_ )
    exact continuousOn_finsetSum Finset.univ (fun j _=>(conR i j).add (conM i j))
  have cp : IsCompact normGramCube := isCompact_closedBall _ _
  obtain ⟨k,K⟩ := (cp.image_of_continuousOn C).bddAbove
  refine ⟨|k|+1,by positivity,fun x hx i j=>?_⟩
  have h : D x≤k := K ⟨x,hx,rfl⟩
  have positive (a b : Fin 2) : 0≤R a b x+M a b x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have q : R i j x+M i j x≤D x := by
    have a : R i j x+M i j x≤∑b:Fin 2,(R i b x+M i b x) :=
      Finset.single_le_sum (fun b (_:b∈Finset.univ)=>positive i b)
        (Finset.mem_univ j)
    exact a.trans (Finset.single_le_sum (fun b (_:b∈Finset.univ)=>
      Finset.sum_nonneg (fun c _=>positive b c)) (Finset.mem_univ i))
  have s : k≤|k| := le_abs_self _
  constructor
  · change R i j x≤|k|+1
    linarith only [q,h,s,show 0≤M i j x from norm_nonneg _]
  · change M i j x≤|k|+1
    linarith only [q,h,s,show 0≤R i j x from norm_nonneg _]

end
end EMClassification
#print axioms EMClassification.norm_gram_root_pair_CTop
#print axioms EMClassification.norm_gram_cube_uniform_actual_derivatives

