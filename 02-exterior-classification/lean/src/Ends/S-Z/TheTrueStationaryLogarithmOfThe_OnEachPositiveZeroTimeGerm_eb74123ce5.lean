import C30RSeatEndsTheVerySamePartlyMissingCountedPhysicalTubeOfTheOriginalDegreeSectionHasASmoothBalancedGaugeInItsActualMeasuredAtlasAndTheTwoArmsAndGenuineNormalMiddleOfItsOwnSpacetimeWriter
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => RealAnglePlane

/-- The true clocked writer (not an independently chosen smooth event)
agrees with the polar parametrization of its own physical original
square.  No bound on the height of the marked hypersurface occurs. -/
theorem the_actual_clocked_zero_time_reference_and_the_gauged_normal_writer_are_the_identical_spacetime_map_near_each_positive_zero_time_point
 {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))(F:StationaryFlow C)(G g:Ω×C→M)(w:C→ℝ)(κ d:ℝ)
 (idG:G=(fun z:Ω×C=>g (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)))
 (move:∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
        H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)):
 let J:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (G ((z.1,z.1),F.eval (-z.2.1) z.2.2))
 let pol:=fun z:ℝ×ℝ×C=>((z.1*Real.exp (κ*z.2.1-w z.2.2),z.1*Real.exp (-(κ*z.2.1-w z.2.2))),z.2.2)
 (∀r:ℝ,∀s (p:ℝ×C),J (r,p.1+s,F.eval s p.2)=H.flow.eval s (J (r,p))) ∧
 (∀r∈Ioo (0:ℝ) d,∀y:C,J=ᶠ[𝓝 (r,(0:ℝ),y)] g∘pol):=by
 classical
 intro J pol
 constructor
 · intro r s p
   have ang:F.eval (-(p.1+s)) (F.eval s p.2)=F.eval (-p.1) p.2:=by rw [←F.add];congr 1 <;> ring
   change H.flow.eval (p.1+s) (G ((r,r),F.eval (-(p.1+s)) (F.eval s p.2)))=H.flow.eval s (H.flow.eval p.1 (G ((r,r),F.eval (-p.1) p.2)))
   rw [ang,←H.flow.add,add_comm p.1 s]
 · intro r hr y
   let un:=fun z:ℝ×ℝ×C=>(z.1,z.1)
   let norm:=fun z:ℝ×ℝ×C=>clockedOriginalNormalMove κ z.2.1 (un z)
   have c₁:Continuous un:=continuous_fst.prodMk continuous_fst
   have c₂:Continuous norm:=by
     change Continuous (fun z:ℝ×ℝ×C=>(Real.exp (κ*z.2.1)*z.1,Real.exp (-(κ*z.2.1))*z.1))
     fun_prop
   have op:IsOpen (truePositiveNormalSquare d):=isOpen_Ioo.prod isOpen_Ioo
   have u0:un (r,(0:ℝ),y)∈truePositiveNormalSquare d:=⟨hr,hr⟩
   have n0:norm (r,(0:ℝ),y)∈truePositiveNormalSquare d:=by change clockedOriginalNormalMove κ 0 (r,r)∈_;rw [clockedOriginalNormalMove_zero];exact ⟨hr,hr⟩
   filter_upwards [c₁.continuousAt.preimage_mem_nhds (op.mem_nhds u0),c₂.continuousAt.preimage_mem_nhds (op.mem_nhds n0)] with z hz hz'
   have act:=move z.2.1 (un z) hz hz' (F.eval (-z.2.1) z.2.2)
   rw [←F.add,add_neg_cancel,F.zero] at act
   change H.flow.eval z.2.1 (G (un z,F.eval (-z.2.1) z.2.2))=g (pol z)
   rw [act,idG]
   apply congrArg g
   refine Prod.ext (Prod.ext ?_ ?_) rfl
   · change Real.exp (-w z.2.2)*(Real.exp (κ*z.2.1)*z.1)=z.1*Real.exp (κ*z.2.1-w z.2.2)
     rw [sub_eq_add_neg,Real.exp_add];ring
   · change Real.exp (-(κ*z.2.1))*z.1/Real.exp (-w z.2.2)=z.1*Real.exp (-(κ*z.2.1-w z.2.2))
     rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_neg (w z.2.2),div_inv_eq_mul];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_clocked_zero_time_reference_and_the_gauged_normal_writer_are_the_identical_spacetime_map_near_each_positive_zero_time_point
