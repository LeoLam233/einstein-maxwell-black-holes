import C30RSeatEndsTheActualCorotatingStationaryGeneratorAndBothOriginalFieldsAreReadOnOneUniformPositivePhysicalSpacetimeRoomOnTheWholeTrueAnnulusAtEveryTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.ChartCovariance ClassificationInput Tod4 WedgeEdge Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*} [TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

theorem the_finite_parameter_smooth_original_stationary_velocity_on_the_true_annulus_has_uniform_bounded_native_components_and_first_partials_with_no_time_restriction
 (O K:Set Y)(oo:IsOpen O)(kc:IsCompact K)(ko:K⊆O)
 (gen:Y→Y)(sign:ℝ):
 let β:=chargedGaussianAngleProjection
 let V:=fun (ε:ℝ)(z:E)=>(ε*sign) • eAxis 0+(gen (β z)).1 • eAxis 2+(gen (β z)).2 • eAxis 3
 ContDiffOn ℝ ∞ (fun z:ℝ×E=>V z.1 z.2) (univ×ˢ(β ⁻¹' O))→
 ∃B≥0,∀ε∈Icc (0:ℝ) 1,∀z:E,β z∈K→∀i j:Ix4,|V ε z i|≤B ∧ |chartPartial (fun q=>V ε q i) z j|≤B:=by
 classical
 intro β V smooth
 let L:=chargedGaussianAngleInjection
 have inv(u:Y):β (L u)=u:=by ext <;>simp [β,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 let H:=fun (p:ℝ×Y)=>V p.1 (L p.2)
 let U:=(univ:Set ℝ)×ˢO
 let S:=Icc (0:ℝ) 1×ˢK
 have hu:IsOpen U:=isOpen_univ.prod oo
 have hk:IsCompact S:=isCompact_Icc.prod kc
 have su:S⊆U:=fun q h=>⟨mem_univ _,ko h.2⟩
 have hc:ContDiffOn ℝ ∞ H U:=by
    have pad:ContDiff ℝ ∞ (fun p:ℝ×Y=>(p.1,L p.2)):=contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
    exact smooth.comp pad.contDiffOn (fun p hp=>⟨mem_univ _,by change β (L p.2)∈O;rw [inv];exact hp.2⟩)
 have actual(ε:ℝ)(z:E):V ε z=H (ε,β z):=by dsimp only [H,V];rw [inv]
 let f:=fun (i:Ix4)(p:ℝ×Y)=>axisRead i (H p)
 have fc(i:Ix4):ContDiffOn ℝ ∞ (f i) U:=(axisRead i).contDiff.contDiffOn.comp hc (fun _ _=>mem_univ _)
 have zero(i:Ix4):∃b:ℝ,∀p∈S,|f i p|≤b:=by
   obtain ⟨b,out⟩:=(hk.image_of_continuousOn (((fc i).continuousOn.mono su).abs)).bddAbove
   exact ⟨b,fun _ hp=>out (mem_image_of_mem _ hp)⟩
 have one(i j:Ix4):∃b:ℝ,∀p∈S,|fderiv ℝ (f i) p (0,β (eAxis j))|≤b:=by
   have sc:ContinuousOn (fun p:ℝ×Y=>fderiv ℝ (f i) p (0,β (eAxis j))) S:=by
     intro p hp
     have c:=(fc i).contDiffAt (hu.mem_nhds (su hp))
     exact ((c.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
   obtain ⟨b,out⟩:=(hk.image_of_continuousOn sc.abs).bddAbove
   exact ⟨b,fun _ hp=>out (mem_image_of_mem _ hp)⟩
 choose a aa using zero;choose b bb using one
 let B:=∑i:Ix4,∑j:Ix4,max 0 (max (a i) (b i j))
 have m(i j:Ix4):max 0 (max (a i) (b i j))≤B:=(Finset.single_le_sum (f:=fun j:Ix4=>max 0 (max (a i) (b i j))) (fun _ _=>le_max_left _ _) (Finset.mem_univ j)).trans
   (Finset.single_le_sum (f:=fun i:Ix4=>∑j:Ix4,max 0 (max (a i) (b i j))) (fun _ _=>Finset.sum_nonneg (fun _ _=>le_max_left _ _)) (Finset.mem_univ i))
 refine ⟨B,Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>le_max_left _ _)),?_⟩
 intro ε he z hz i j
 have here:(ε,β z)∈S:=⟨he,hz⟩
 refine ⟨?_,?_⟩
 · rw [actual]
   exact (((aa i _ here).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (m i j)
 · let P:E→ℝ×Y:=fun w=>(ε,β w)
   let J:E→L[ℝ]ℝ×Y:=(0:E→L[ℝ]ℝ).prod β
   have ray:HasFDerivAt P J z:=(hasFDerivAt_const ε z).prodMk β.hasFDerivAt
   have der:=((fc i).contDiffAt (hu.mem_nhds (su here))).differentiableAt (by simp)
   have eq:(fun w:E=>V ε w i)=(f i ∘ P):=by ext w;change V ε w i=H (ε,β w) i;rw [actual]
   rw [eq,chartPartial,(der.hasFDerivAt.comp z ray).fderiv]
   exact (((bb i j _ here).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (m i j)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_finite_parameter_smooth_original_stationary_velocity_on_the_true_annulus_has_uniform_bounded_native_components_and_first_partials_with_no_time_restriction
