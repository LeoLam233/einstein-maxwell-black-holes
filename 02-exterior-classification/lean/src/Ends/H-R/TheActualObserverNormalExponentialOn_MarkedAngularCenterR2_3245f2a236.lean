import C30RSeatEndsTheActualMarkedOriginOnTheMeasuredComponentWritesItsOwnSmoothReciprocalAngleWithTheOriginalTwoNormalFootOfThatVeryDoubleLabelR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The genuine four-inverse on the actual measured label, not an inverse
on an independently parametrized copy of the projected double surface. -/
theorem the_two_true_observer_normalized_material_legs_and_the_measured_label_at_their_actual_common_foot_have_one_physical_inverse_smooth_in_the_original_four_variables
 (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(tag:C→H.originalPhysicalSeparatedDoubleSurface)(x:C)
 (room:MaterialRoomAt tag x)(read:witnessedPhysicalAngularReader (fun y:C=>(tag y).val.point) x)
 (legs:SameOriginalMaterialObserverLegReading H B h (tag x)):
 let q:=fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let F:=fun z:Ω×C=>H.actualExpBase (phase (tag z.2) z.1.1 z.1.2)
 let z₀:Ω×C:=(0,x)
 ∃G:OpenPartialHomeomorph (Ω×C) M,z₀∈G.source ∧ F=ᶠ[𝓝 z₀]G ∧ ContMDiffAt STModel L ∞ G.symm (F z₀):=by
 classical
 intro q phase F z₀
 let m:=tag x;let A:=B m;let p:=q m
 let e:=extChartAt STModel p;let ch:=chartAt E p
 let Y:=OriginalCornerTransversePlane A.room.axis
 let Q:=A.room.actualAngularLipImmersion
 let η:=fun y:C=>A.room.actualDoubleAngle (q (tag y))
 let k:=fun (t:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot t).flow) (y,0) ((0,1):Y×ℝ)
 obtain ⟨c,cx,c0,cr,_,_,cb⟩:=the_original_lip_projection_and_its_two_reciprocal_physical_readers_are_an_actual_smooth_change_from_the_measured_end_angle_to_the_given_foot_plane H tag x room read A
 obtain ⟨T,tin,tr⟩:=room
 have tc:ContinuousAt tag x:=(T.continuousAt tin).congr tr.symm
 obtain ⟨a,b,sa,sb,ap,bp,η0,_,real⟩:=legs
 let J:=fun z:ℝ×ℝ×Y=>H.actualExpBase (Q z.2.2,chartBackward p (Q z.2.2)
     (z.1 • (a z.2.2 • k true z.2.2)+z.2.1 • (b z.2.2 • k false z.2.2)))
 let D:=((OpenPartialHomeomorph.refl Ω).prod c).trans (Homeomorph.prodAssoc ℝ ℝ Y).toOpenPartialHomeomorph
 have dx:z₀∈D.source:=⟨⟨trivial,cx⟩,trivial⟩
 have zero:D z₀=(0:ℝ×ℝ×Y):=Prod.ext rfl (Prod.ext rfl c0)
 have rt:Tendsto (fun z:Ω×C=>tag z.2) (𝓝 z₀) (𝓝 m):=(tc.comp continuousAt_snd).tendsto
 have rep:∀ᶠ z in 𝓝 z₀,F z=J (D z):=by
   filter_upwards [rt.eventually real,(continuous_snd.tendsto z₀).eventually cr] with z rz cz
   change H.actualExpBase (phase (tag z.2) z.1.1 z.1.2)=J (z.1.1,z.1.2,c z.2)
   change c z.2=η z.2 at cz
   rw [cz]
   exact congrArg H.actualExpBase (rz z.1.1 z.1.2)
 obtain ⟨zeroJ,_,_,within,K,ks,kt,kr,k0,ksm,_,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds a b sa sb ap bp
 have dto:Tendsto D (𝓝 z₀) (𝓝 (0:ℝ×ℝ×Y)):=zero ▸ (D.continuousAt dx).tendsto
 have inside:∀ᶠ z in 𝓝 z₀,F z∈ch.source:=by
   filter_upwards [dto.eventually within,rep] with z W eq
   rw [eq];simpa only [J,ch,e,extChartAt_source] using W.2
 have rid:∀ᶠ z in 𝓝 z₀,K (D z)=ch (F z):=by
   filter_upwards [rep] with z hz
   rw [hz];exact kr (D z)
 let G:=D.trans (K.trans ch.symm)
 have fzero:F z₀=Q 0:=rep.self_of_nhds.trans ((congrArg J zero).trans zeroJ)
 have fch:ch (F z₀)=e (Q 0):=congrArg ch fzero
 have kt₁:K (D z₀)∈ch.target:=(rid.self_of_nhds).symm ▸ ch.map_source inside.self_of_nhds
 have kt₂:D z₀∈K.source:=zero.symm ▸ ks
 have gd:z₀∈G.source:=⟨dx,kt₂,kt₁⟩
 have wr:F=ᶠ[𝓝 z₀]G:=by
   filter_upwards [rid,inside] with z rz iz
   change F z=ch.symm (K (D z))
   rw [rz,ch.left_inv iz]
 have proj₁:ContDiff ℝ ∞ (fun z:ℝ×ℝ×Y=>z.1):=contDiff_fst
 have proj₂:ContDiff ℝ ∞ (fun z:ℝ×ℝ×Y=>z.2.1):=contDiff_fst.comp contDiff_snd
 have proj₃:ContDiff ℝ ∞ (fun z:ℝ×ℝ×Y=>z.2.2):=contDiff_snd.comp contDiff_snd
 let A₀:=𝓘(ℝ,ℝ×ℝ×Y)
 have dn:ContMDiff A₀ I₂ ∞ (fun z:ℝ×ℝ×Y=>(z.1,z.2.1)):=contMDiff_iff_contDiff.mpr (proj₁.prodMk proj₂)
 have ar:ContMDiff A₀ 𝓘(ℝ,Y) ∞ (fun z:ℝ×ℝ×Y=>z.2.2):=contMDiff_iff_contDiff.mpr proj₃
 have ang:ContMDiffAt A₀ I₂ ∞ (fun z:ℝ×ℝ×Y=>c.symm z.2.2) 0:=by
   have h₁:ContMDiffAt A₀ 𝓘(ℝ,Y) ∞ (fun z:ℝ×ℝ×Y=>z.2.2) 0:=ar 0
   have h₂:=cb.comp (0:ℝ×ℝ×Y) h₁
   exact h₂
 have dr:ContMDiffAt A₀ L ∞ D.symm 0:=(dn 0).prodMk ang
 have cs:ContMDiffAt STModel STModel ∞ ch (F z₀):=(contMDiffOn_chart (I:=STModel) (x:=p)).contMDiffAt (ch.open_source.mem_nhds inside.self_of_nhds)
 have kS:ContMDiffAt STModel A₀ ∞ K.symm (ch (F z₀)):=fch.symm ▸ (contMDiffAt_iff_contDiffAt.mpr ksm)
 have dz:K.symm (ch (F z₀))=0:=fch ▸ k0
 have dr':ContMDiffAt A₀ L ∞ D.symm (K.symm (ch (F z₀))):=dz.symm ▸ dr
 refine ⟨G,gd,wr,?_⟩
 have mid:=kS.comp (F z₀) cs
 have joined:=dr'.comp (F z₀) mid
 exact joined
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_true_observer_normalized_material_legs_and_the_measured_label_at_their_actual_common_foot_have_one_physical_inverse_smooth_in_the_original_four_variables
