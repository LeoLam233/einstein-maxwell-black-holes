import C30RSeatEndsTheOriginalStationaryIsometryReadsBothPhysicalTensorsOnAnyActualLocallyTranslatedMaterialWriterAndEveryTrueJetOfAPeriodicCoefficientOnItsOpenAnnulusR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


/-- Deep in the true charged extremal end both physical tensors have a
genuine rescaled time period. The coefficients are those of the very same
writer on which the annular estimates are proved, not of an abstract
periodic extension. -/
theorem the_metric_and_Faraday_coefficients_of_the_actual_normalized_corotating_writer_have_a_positive_scaled_time_period_on_every_fixed_positive_ratio_annulus_of_the_same_zero_gravity_end
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)(T:ℝ)
 (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)
 (V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (Γ:↥c.val→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)(Φ:↥c.val×ℝ→↥c.val):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃σ>0,∀B>0,∃η>0,∀(i:↥c.val) ε,ε∈Ioo (0:ℝ) η→
 let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
 ∀z:E,axisRead 1 z∈Ioo (0:ℝ) B→
 restMassActualNativeSpacetimeTensorPull X H.g (z+(ε*σ) • eAxis 0)=restMassActualNativeSpacetimeTensorPull X H.g z ∧
 restMassActualNativeSpacetimeTensorPull X H.F (z+(ε*σ) • eAxis 0)=restMassActualNativeSpacetimeTensorPull X H.F z:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q J
 obtain ⟨σ,σp,old⟩:=period
 have signfix(y:↥c.val):D.P.eval (orientedStationaryTime up σ) y=y:=by
   apply Subtype.ext;rw [model.2.2.1];simpa only [show orientedStationaryTime up (orientedStationaryTime up σ)=σ by cases up <;>simp [orientedStationaryTime]] using old y.val y.property
 have fix(y:↥c.val):D.P.eval σ y=y:=by
   cases up
   · have h:D.P.eval (-σ) (D.P.eval σ y)=D.P.eval σ y:=signfix _
     rw [←D.P.add,neg_add_cancel,D.P.zero] at h;exact h.symm
   · exact signfix _
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,δ,δp,flight⟩:=model
 obtain ⟨k,co⟩:=c.property
 have ck:connectedComponent k=c.val:=co
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (ck ▸ geom.2.1)
 obtain ⟨g,hg⟩:=(isCompact_range gc).bddAbove
 let m:=max 1 g
 have mp:0<m:=zero_lt_one.trans_le (le_max_left _ _)
 refine ⟨σ,σp,?_⟩;intro B bp
 have bp':0<B+1:=by linarith
 refine ⟨δ/(m*(B+1)),div_pos δp (mul_pos mp bp'),?_⟩
 intro i ε ep X z hz
 let shift:=(ε*σ) • eAxis 0
 apply a_genuine_spacetime_writer_intertwining_one_native_time_translation_and_the_original_stationary_isometry_has_identical_metric_and_field_rows_on_both_sides_of_that_translation H X shift (orientedStationaryTime up σ) z
 filter_upwards [(axisRead 1).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)] with w hw
 let r:=axisRead 1 w;let t:=axisRead 0 w;let θ:=(chartAt Ω i).symm (chargedGaussianAngleProjection w)
 let y:=Φ (θ,-Real.log (ε*r))
 have r0:0<r:=hw.1
 have raw:Γ y*(ε*r)∈Ioo (-δ) δ:=by
   have l:=mul_pos (gp y) (mul_pos ep.1 r0)
   have gr:Γ y*r<m*(B+1):=(mul_le_mul_of_nonneg_right ((hg (mem_range_self y)).trans (le_max_right _ _)) r0.le).trans_lt (mul_lt_mul_of_pos_left (hw.2.trans (lt_add_one B)) mp)
   have b:ε*(Γ y*r)<δ:=(mul_lt_mul_of_pos_left gr ep.1).trans ((lt_div_iff₀ (mul_pos mp bp')).mp ep.2)
   exact ⟨(neg_lt_zero.mpr δp).trans l,(by linarith only [show Γ y*(ε*r)=ε*(Γ y*r) by ring,b])⟩
 have act:=((flight _ raw (t/ε-1/(ε*r),y)).2.1 σ)
 rw [fix] at act
 have r₁:axisRead 1 (w+shift)=r:=by simp [r,shift,axisRead,eAxis]
 have t₁:axisRead 0 (w+shift)=t+ε*σ:=by simp [t,shift,axisRead,eAxis]
 have y₁:chargedGaussianAngleProjection (w+shift)=chargedGaussianAngleProjection w:=by ext <;>simp [shift,chargedGaussianAngleProjection,axisRead,eAxis]
 change J _ (_,_) = H.flow.eval (orientedStationaryTime up σ) (J (Γ y*(ε*r)) (t/ε-1/(ε*r),y))
 dsimp only [originalLinearPhaseReading]
 rw [r₁,t₁,y₁]
 have time:(t+ε*σ)/ε-1/(ε*r)=(t/ε-1/(ε*r))+σ:=by field_simp [ep.1.ne',r0.ne'];ring
 rw [time];exact act
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_metric_and_Faraday_coefficients_of_the_actual_normalized_corotating_writer_have_a_positive_scaled_time_period_on_every_fixed_positive_ratio_annulus_of_the_same_zero_gravity_end
