import integration_tod3.SpinActualPhysicalCutoffGradient
import integration_tod3.RestActualOriginalClosedTailCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

def actualSpinDoubleSignedProfile (z:ℝ):ℝ:=
  z+(4-z)*Real.smoothTransition (z-2)+(-4-z)*Real.smoothTransition (-z-2)

theorem actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign:
    ContDiff ℝ ∞ actualSpinDoubleSignedProfile ∧
    (∀z:ℝ,|z|≤2→actualSpinDoubleSignedProfile z=z) ∧
    (∀z:ℝ,3≤z→actualSpinDoubleSignedProfile z=4) ∧
    (∀z:ℝ,z≤ -3→actualSpinDoubleSignedProfile z= -4) ∧
    (∀z:ℝ,0<actualSpinDoubleSignedProfile z↔0<z) ∧
    (∀z:ℝ,|actualSpinDoubleSignedProfile z|≤2→|z|≤2):=by
  have sm:ContDiff ℝ ∞ actualSpinDoubleSignedProfile:=by unfold actualSpinDoubleSignedProfile;fun_prop
  have center (z:ℝ) (hz:|z|≤2):actualSpinDoubleSignedProfile z=z:=by
    obtain ⟨l,r⟩:=abs_le.mp hz
    simp only [actualSpinDoubleSignedProfile,Real.smoothTransition.zero_of_nonpos (show z-2≤0 by linarith only [r]),Real.smoothTransition.zero_of_nonpos (show -z-2≤0 by linarith only [l]),mul_zero,add_zero]
  have hi (z:ℝ) (hz:3≤z):actualSpinDoubleSignedProfile z=4:=by
    rw [actualSpinDoubleSignedProfile,Real.smoothTransition.one_of_one_le (by linarith : 1≤z-2),Real.smoothTransition.zero_of_nonpos (by linarith : -z-2≤0)]
    ring
  have lo (z:ℝ) (hz:z≤-3):actualSpinDoubleSignedProfile z= -4:=by
    rw [actualSpinDoubleSignedProfile,Real.smoothTransition.one_of_one_le (by linarith : 1≤-z-2),Real.smoothTransition.zero_of_nonpos (by linarith : z-2≤0)]
    ring
  have positive (z:ℝ) (h:2<z):2<actualSpinDoubleSignedProfile z:=by
    by_cases B:3≤z
    · rw [hi z B];norm_num
    rw [actualSpinDoubleSignedProfile,Real.smoothTransition.zero_of_nonpos (by linarith : -z-2≤0),mul_zero,add_zero]
    exact h.trans_le (le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)))
  have negative (z:ℝ) (h:z< -2):actualSpinDoubleSignedProfile z< -2:=by
    by_cases B:z≤ -3
    · rw [lo z B];norm_num
    rw [actualSpinDoubleSignedProfile,Real.smoothTransition.zero_of_nonpos (by linarith : z-2≤0),mul_zero,add_zero]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.smoothTransition.nonneg _))).trans_lt h
  refine ⟨sm,center,hi,lo,fun z=>?_,fun z h=>?_⟩
  · by_cases h:z< -2
    · constructor <;> intro wrong <;> linarith only [wrong,h,negative z h]
    by_cases p:2<z
    · constructor <;> intro _ <;> linarith only [p,positive z p]
    rw [center _ (abs_le.mpr ⟨le_of_not_gt h,le_of_not_gt p⟩)]
  · by_contra! no
    obtain lr|rl:=lt_or_gt_of_ne (show z≠0 from fun zz=>by rw [zz,abs_zero] at no;linarith) 
    · have N:z< -2:=by rw [abs_of_neg lr] at no;linarith only [no]
      exact (not_lt_of_ge (abs_le.mp h).1) (negative z N)
    · have P:2<z:=by rwa [abs_of_pos rl] at no
      exact (not_lt_of_ge (abs_le.mp h).2) (positive z P)

variable {M B:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
structure ActualPhysicalSphericalSeamNormalCover (M B:Type*) [TopologicalSpace M] [ChartedSpace SpaceModel M]
    (U:Set M) where
  O:B→Set M
  openO:∀i,IsOpen (O i)
  originalOpen:IsOpen U
  t:B→M→ℝ
  regular:∀i,ContMDiffOn CutModel RModel ∞ (t i) (O i)
  disjoint:Pairwise (fun i j=>Disjoint (O i) (O j))
  sign:∀i x,x∈O i→(x∈U↔0<t i x)
  seam:frontier U⊆⋃i,O i
  closedBand:∀i,IsClosed {x | x∈O i ∧ |t i x|≤3}

namespace ActualPhysicalSphericalSeamNormalCover
variable {U:Set M}
def signed (D:ActualPhysicalSphericalSeamNormalCover M B U) (x:M):ℝ:=by
  classical
  exact if O:∃i,x∈D.O i then actualSpinDoubleSignedProfile (D.t O.choose x) else if x∈U then 4 else -4

theorem read (D:ActualPhysicalSphericalSeamNormalCover M B U) (i:B) (x:M) (hx:x∈D.O i):
    D.signed x=actualSpinDoubleSignedProfile (D.t i x):=by
  classical
  have q:∃k,x∈D.O k:=⟨i,hx⟩
  have h:q.choose=i:=by by_contra ne;exact (Set.disjoint_left.mp (D.disjoint ne)) q.choose_spec hx
  simp only [signed,dite_eq_left q,h]

theorem positive (D:ActualPhysicalSphericalSeamNormalCover M B U) (x:M):0<D.signed x↔x∈U:=by
  classical
  by_cases o:∃i,x∈D.O i
  · obtain ⟨i,h⟩:=o
    rw [D.read i x h,actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.2.2.2.1,D.sign i x h]
  · simp only [signed,dite_eq_right o];split <;> rename_i h <;> simp [h]

theorem normal_germ (D:ActualPhysicalSphericalSeamNormalCover M B U) (i:B) (x:M) (hx:x∈D.O i) (late:|D.t i x|<2):
    D.signed=ᶠ[𝓝 x]D.t i:=by
  have c:ContinuousAt (D.t i) x:=(D.regular i).continuousOn.continuousAt ((D.openO i).mem_nhds hx)
  filter_upwards [(D.openO i).mem_nhds hx,c.abs.eventually_lt continuousAt_const late] with y hy hu
  exact (D.read i y hy).trans (actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.1 _ hu.le)

theorem global [Fintype B] (D:ActualPhysicalSphericalSeamNormalCover M B U):
    ContMDiff CutModel RModel ∞ D.signed ∧ {x |0<D.signed x}=U ∧
      ∀i x,x∈D.O i→|D.t i x|<2→D.signed=ᶠ[𝓝 x]D.t i:=by
  classical
  refine ⟨fun x=>?_,Set.ext (fun x=>D.positive x),D.normal_germ⟩
  by_cases o:∃i,x∈D.O i
  · obtain ⟨i,h⟩:=o
    have g:D.signed=ᶠ[𝓝 x](actualSpinDoubleSignedProfile ∘ D.t i):=by
      filter_upwards [(D.openO i).mem_nhds h] with y hy
      exact D.read i y hy
    exact ((actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.1.contMDiff.contMDiffAt).comp x ((D.regular i x h).contMDiffAt ((D.openO i).mem_nhds h))).congr_of_eventuallyEq g
  let K:=⋃i,{x|x∈D.O i ∧ |D.t i x|≤3}
  have closed:IsClosed K:=isClosed_iUnion_of_finite D.closedBand
  have kn:x∉K:=by intro h;obtain ⟨i,h⟩:=Set.mem_iUnion.mp h;exact o ⟨i,h.1⟩
  have far (y:M) (off:y∉K):D.signed y=(if y∈U then (4:ℝ) else -4):=by
    by_cases yi:∃i,y∈D.O i
    · obtain ⟨i,h⟩:=yi
      rw [D.read i y h]
      have large : 3 < |D.t i y| := lt_of_not_ge (fun t=>off (Set.mem_iUnion.mpr ⟨i,h,t⟩))
      by_cases u:y∈U
      · rw [ite_eq_left u];have a:0<D.t i y:=(D.sign i y h).mp u
        rw [abs_of_pos a] at large
        exact actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.2.1 _ large.le
      · rw [ite_eq_right u];have a:D.t i y≤0:=le_of_not_gt (fun z=>u ((D.sign i y h).mpr z))
        rw [abs_of_nonpos a] at large
        exact actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign.2.2.2.1 _ (by linarith only [large])
    · simp [signed,yi]
  by_cases u:x∈U
  · have g:D.signed=ᶠ[𝓝 x](fun _=>(4:ℝ)):=by
      filter_upwards [closed.isOpen_compl.mem_nhds kn,D.originalOpen.mem_nhds u] with z ko zu;rw [far z ko,ite_eq_left zu]
    exact contMDiffAt_const.congr_of_eventuallyEq g
  · have ucl:x∉closure U:=fun h=>o (Set.mem_iUnion.mp (D.seam (show x∈frontier U from ⟨h,fun z=>u (interior_subset z)⟩)))
    have g:D.signed=ᶠ[𝓝 x](fun _=>(-4:ℝ)):=by
      filter_upwards [closed.isOpen_compl.mem_nhds kn,isClosed_closure.isOpen_compl.mem_nhds ucl] with z ko zu
      rw [far z ko,ite_eq_right (fun zz=>zu (subset_closure zz))]
    exact contMDiffAt_const.congr_of_eventuallyEq g
end ActualPhysicalSphericalSeamNormalCover
#print axioms actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign
#print axioms ActualPhysicalSphericalSeamNormalCover.global
end
end EMClassification.Tod3.SpinEnd
