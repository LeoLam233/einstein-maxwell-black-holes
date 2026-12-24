import TOD4_TOD5_GRAPH_ACTUAL_A_COMPACT_MAXIMAL_HEIGHT_PAYS_THE_WEIGHTED_ANGLE_ESTIMATE_AT_ITS_OWN_TRUE_THREE_DIRECTION_MAXIMUM_R4
import TOD2_NORM_GAUSS_PULL_R5

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A true straight line in the actual induced normal chart reads both
of the graph's Frechet jets with no extra acceleration. -/
theorem c30rLead14_true_native_line_has_both_same_derivatives
    (f : SpaceModel→ℝ) (x z : SpaceModel)
    (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (C : ContDiffOn ℝ 2 f U) :
    deriv (f∘normCutLine x z) 0=fderiv ℝ f x z ∧
    deriv (deriv (f∘normCutLine x z)) 0=
      fderiv ℝ (fun y=>fderiv ℝ f y z) x z := by
  let h := normCutLine x z
  have h0 : h 0=x := by simp [h,normCutLine]
  have hd (t : ℝ) : HasDerivAt h z t := by
    unfold h normCutLine
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const z).const_add x)
  have nh : ∀ᶠ t in 𝓝 (0:ℝ),h t∈U :=
    ((hd 0).continuousAt.tendsto.eventually (show U∈𝓝 (h 0) by rw [h0]; exact Uo.mem_nhds X))
  let p := fun y=>fderiv ℝ f y z
  have pC : ContDiffOn ℝ 1 p U :=
    (C.fderiv_of_isOpen Uo (m:=1) (by norm_num)).clm_apply (contDiffOn_const (c:=z))
  have E : deriv (f∘h)=ᶠ[𝓝 (0:ℝ)] (p∘h) := by
    filter_upwards [nh] with t HT
    have fD := (C.contDiffAt (Uo.mem_nhds HT)).differentiableAt (by decide)
    exact (fD.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  refine ⟨?_,?_⟩
  · have d := (C.contDiffAt (Uo.mem_nhds X)).differentiableAt (by decide)
    exact (norm_cut_line_derivative f (A:=z) d).deriv
  · rw [E.deriv_eq]
    have d := (pC.contDiffAt (Uo.mem_nhds X)).differentiableAt (by decide)
    exact (norm_cut_line_derivative p (A:=z) d).deriv

/-- Read the weighted test at exactly the actual three curves in one
genuine native graph chart. The path domain is the common preimage of
the original chart's open set, not prescribed directions abstractly. -/
theorem c30rLead14_native_maximum_prices_use_the_same_graph_chart
    {X : Type*} [TopologicalSpace X] (sig v : X→ℝ)
    (a₀ C : ℝ) (P : ∀ q,1≤v q) (q : X)
    (φ : SpaceModel→X) (x : SpaceModel) (z : Ix3→SpaceModel) (U : Set SpaceModel)
    (Uo : IsOpen U) (Xu : x∈U) (point : φ x=q) (CT : ContinuousAt φ x)
    (Sc : ContDiffOn ℝ 2 (sig∘φ) U) (Vc : ContDiffOn ℝ 2 (v∘φ) U)
    (a : ℝ) (al : a₀≤a)
    (grad : (∑ i : Ix3,(fderiv ℝ (sig∘φ) x (z i))^2)=a^2*((v q)^2-1))
    (lapS : -(C*(v q)^2)≤∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (sig∘φ) y (z i)) x (z i))
    (lapV :
      let η := (Real.log∘v)∘φ
      (1/4)*(∑ i : Ix3,(fderiv ℝ η x (z i))^2)-C*(v q)^2≤
        ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i)) :
    ∃ (p : Ix3→ℝ→X) (I : Set ℝ) (a : ℝ),IsOpen I∧(0:ℝ)∈I∧a₀≤a∧
      (∀ i,p i 0=q∧ContinuousAt (p i) 0∧
        ContDiffOn ℝ 2 (sig∘p i) I∧ContDiffOn ℝ 2 ((Real.log∘v)∘p i) I)∧
      (∑ i : Ix3,(deriv (sig∘p i) 0)^2)=a^2*((v q)^2-1)∧
      -(C*(v q)^2)≤(∑ i : Ix3,deriv (deriv (sig∘p i)) 0)∧
      (1/4)*(∑ i : Ix3,(deriv ((Real.log∘v)∘p i) 0)^2)-C*(v q)^2≤
        ∑ i : Ix3,deriv (deriv ((Real.log∘v)∘p i)) 0 := by
  let l (i : Ix3) := normCutLine x (z i)
  let p (i : Ix3) := φ∘l i
  let I := ⋂ i : Ix3,l i ⁻¹' U
  have lc (i : Ix3) : ContDiff ℝ 2 (l i) := by
    unfold l normCutLine
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have l0 (i : Ix3) : l i 0=x := by simp [l,normCutLine]
  have Io : IsOpen I :=
    isOpen_iInter_of_finite (fun i=>Uo.preimage (lc i).continuous)
  have O : (0:ℝ)∈I := by
    refine mem_iInter.mpr fun i=>?_ 
    change l i 0∈U
    rwa [l0 i]
  have M (i : Ix3) : MapsTo (l i) I U := fun _ T=>mem_iInter.mp T i
  have K : ContDiffOn ℝ 2 ((Real.log∘v)∘φ) U :=
    Vc.log (fun y _=>(zero_lt_one.trans_le (P (φ y))).ne')
  have Ds (i : Ix3) := c30rLead14_true_native_line_has_both_same_derivatives (sig∘φ) x (z i) U Uo Xu Sc
  have Dv (i : Ix3) := c30rLead14_true_native_line_has_both_same_derivatives ((Real.log∘v)∘φ) x (z i) U Uo Xu K
  refine ⟨p,I,a,Io,O,al,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,Sc.comp (lc i).contDiffOn (M i),K.comp (lc i).contDiffOn (M i)⟩
    · change φ (l i 0)=q; rw [l0 i,point]
    · exact CT.comp_of_eq (lc i).continuous.continuousAt (l0 i)
  · have eq : (∑ i : Ix3,(deriv (sig∘p i) 0)^2)=∑ i : Ix3,(fderiv ℝ (sig∘φ) x (z i))^2 :=
      Finset.sum_congr rfl (fun i _=>congrArg (fun a : ℝ=>a^2) (Ds i).1)
    exact eq.trans grad
  · have eq : (∑ i : Ix3,deriv (deriv (sig∘p i)) 0)=
        ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (sig∘φ) y (z i)) x (z i) :=
      Finset.sum_congr rfl (fun i _=>(Ds i).2)
    exact lapS.trans_eq eq.symm
  · let η := (Real.log∘v)∘φ
    have eg : (∑ i : Ix3,(deriv ((Real.log∘v)∘p i) 0)^2)=
        ∑ i : Ix3,(fderiv ℝ η x (z i))^2 :=
      Finset.sum_congr rfl (fun i _=>congrArg (fun a : ℝ=>a^2) (Dv i).1)
    have el : (∑ i : Ix3,deriv (deriv ((Real.log∘v)∘p i)) 0)=
        ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i) :=
      Finset.sum_congr rfl (fun i _=>(Dv i).2)
    rw [eg,el]
    exact lapV

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_native_line_has_both_same_derivatives
#print axioms EMClassification.Tod4.c30rLead14_native_maximum_prices_use_the_same_graph_chart
