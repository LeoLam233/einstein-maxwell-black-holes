import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRIPLE_PHYSICAL_PROJECTIONS
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BUNDLE_R5
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2

/-! Every true written smooth height whose three orders carry
the actual Hölder prices enters the exact chart core; both
axis FTC identities are proved on the original line and its
original first derivative. No closure or projection of the
height is used at this entrance. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section

theorem actualFilling_chart_axis_FTC_reads_physical_jet
    {S : Set SpaceModel} (T : ActualFillingHolderAxisSegment S)
    (f : SpaceModel→ℝ) (F : ∀ x∈S,DifferentiableAt ℝ f x)
    (h : S→ℝ) (H : Continuous h)
    (read : ∀ x : S,h x=chartDirectional (endUnitAxis T.axis) f x.val) :
    f (T.path T.right).val-f (T.path T.left).val=∫ t in T.left..T.right,h (T.path t) := by
  let l := fun t : ℝ=>T.center+t • endUnitAxis T.axis
  have d (t : ℝ) (ht : t∈uIcc T.left T.right) :
      HasDerivAt (f∘l) (h (T.path t)) t := by
    have L : HasDerivAt l (endUnitAxis T.axis) t := by
      simpa only [l,id_eq,one_smul] using (((hasDerivAt_id t).smul_const (endUnitAxis T.axis)).const_add T.center)
    have Lt : l t=(T.path t).val := (T.reads t ht).symm
    have df : DifferentiableAt ℝ f (l t) := F _ (Lt.symm ▸ (T.path t).property)
    have J := df.hasFDerivAt.comp_hasDerivAt t L
    change HasDerivAt (f∘l) (chartDirectional (endUnitAxis T.axis) f (l t)) t at J
    rwa [Lt,←read (T.path t)] at J
  have R := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((H.comp T.pathContinuous).intervalIntegrable T.left T.right)
  have a : l T.left=(T.path T.left).val := (T.reads T.left left_mem_uIcc).symm
  have b : l T.right=(T.path T.right).val := (T.reads T.right right_mem_uIcc).symm
  change (∫ t in T.left..T.right,h (T.path t))=f (l T.right)-f (l T.left) at R
  rw [a,b] at R
  exact R.symm

theorem actualFilling_true_smooth_chart_jet_enters_closed_core
    {S : Set SpaceModel} (O : Opens SpaceModel) (SO : S⊆O)
    (α C : ℝ) (_C₀ : 0≤C) (u : SpaceModel→ℝ) (U : ContDiffOn ℝ 2 u O)
    (b : ActualGraphLocalScalarHolderBound S α C u)
    (g : ∀ i,ActualGraphLocalScalarHolderBound S α C (graphDir (endUnitAxis i) u))
    (h : ∀ i j,ActualGraphLocalScalarHolderBound S α C (fun x=>graphCoreHessian u x i j)) :
    ∃ F : ActualFillingClosedHolderJet S α,
      (∀ x : S,F.val.1.val.1 x=u x.val) ∧
      (∀ i (x : S),(actualFillingLocalHolderFirst S α i F.val).val.1 x=
        graphDir (endUnitAxis i) u x.val) ∧
      ∀ i j (x : S),(actualFillingLocalHolderSecond S α i j F.val).val.1 x=graphCoreHessian u x.val j i := by
  classical
  let v := fun i=>graphDir (endUnitAxis i) u
  let w := fun i j x=>graphCoreHessian u x j i
  have vC (i : Ix3) : ContDiffOn ℝ 1 (v i) O :=
    (U.fderiv_of_isOpen O.isOpen (m:=1) (by norm_num)).clm_apply contDiffOn_const
  have wC (i j : Ix3) : ContinuousOn (w i j) O :=
    ((vC i).fderiv_of_isOpen O.isOpen (m:=0) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have pack (f : SpaceModel→ℝ) (D : ContinuousOn f O)
      (A : ActualGraphLocalScalarHolderBound S α C f) :
      ∃ q : actualGraphHolderSubmodule S α,∀ x : S,q.val.1 x=f x.val := by
    let p := fun x : S=>f x.val
    have c : Continuous p := continuousOn_iff_continuous_domRestrict.mp (D.mono SO)
    let q := actualGraphHolderBundle α p c C C (fun x=>A.1 _ x.property) (fun x y=>by
      change |f x.val-f y.val|≤C*(dist x.val y.val)^α
      simpa only [←dist_eq_norm] using A.2 x.val x.property y.val y.property)
    exact ⟨q,fun x=>actualGraphHolderBundle_value α p c C C _ _ x⟩
  obtain ⟨L,Lr⟩ := pack u U.continuousOn b
  choose V VV using fun i=>pack (v i) (vC i).continuousOn (g i)
  choose W WW using fun i j=>pack (w i j) (wC i j) (h j i)
  let J : ActualFillingLocalHolderJet S α :=
    (L,actualFillingHolderTripleOf V,actualFillingHolderTripleOf (fun i=>actualFillingHolderTripleOf (W i)))
  have Vj (i : Ix3) : actualFillingLocalHolderFirst S α i J=V i := by
    change actualFillingHolderTripleProjection i (actualFillingHolderTripleOf V)=_
    exact actualFillingHolderTripleOf_projection V i
  have Wj (i j : Ix3) : actualFillingLocalHolderSecond S α i j J=W i j := by
    change actualFillingHolderTripleProjection j
      (actualFillingHolderTripleProjection i (actualFillingHolderTripleOf (fun i=>actualFillingHolderTripleOf (W i))))=_
    rw [actualFillingHolderTripleOf_projection,actualFillingHolderTripleOf_projection]
  have Q (T : ActualFillingHolderAxisSegment S) :
      J.1.val.1 (T.path T.right)-J.1.val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderFirst S α T.axis J).val.1 (T.path t) := by
    rw [Vj]
    change L.val.1 _-L.val.1 _=_
    rw [Lr,Lr]
    exact actualFilling_chart_axis_FTC_reads_physical_jet T u
      (fun x hx=>(U.contDiffAt (O.isOpen.mem_nhds (SO hx))).differentiableAt (by norm_num))
      (V T.axis).val.1 (V T.axis).val.1.continuous (VV T.axis)
  have R (i : Ix3) (T : ActualFillingHolderAxisSegment S) :
      (actualFillingLocalHolderFirst S α i J).val.1 (T.path T.right)-
        (actualFillingLocalHolderFirst S α i J).val.1 (T.path T.left)=
        ∫ t in T.left..T.right,(actualFillingLocalHolderSecond S α i T.axis J).val.1 (T.path t) := by
    rw [Vj,Wj,VV,VV]
    exact actualFilling_chart_axis_FTC_reads_physical_jet T (v i)
      (fun x hx=>((vC i).contDiffAt (O.isOpen.mem_nhds (SO hx))).differentiableAt (by norm_num))
      (W i T.axis).val.1 (W i T.axis).val.1.continuous (WW i T.axis)
  obtain ⟨J',e⟩ := actualFilling_same_holder_jets_enter_without_smooth_density α J Q R
  refine ⟨J',?_⟩
  rw [e]
  exact ⟨Lr,fun i x=>by rw [Vj];exact VV i x,fun i j x=>by rw [Wj];exact WW i j x⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_chart_axis_FTC_reads_physical_jet
#print axioms EMClassification.Tod4.actualFilling_true_smooth_chart_jet_enters_closed_core