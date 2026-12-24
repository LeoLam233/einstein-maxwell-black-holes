import C30RSeatEndsTheCommonMarkedMaterialMiddleOfAnActualPartlyMissingComponentSendsEveryGenuinePositiveNormalEventThroughTheOriginalClockWithItsOwnMeasuredMultiplierR2
import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_original_observers_measured_gain_is_the_actual_stationary_multiplier_at_each_source_point_of_the_attained_middle_in_the_same_genuine_normal_tube
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (act:∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (hp:∀m,0<h m)(sys:TrueMeasuredBoostSystem H B)(T a:ℝ)
    (price:∀u:U,u.val∈c.val→theGenuineMarkedMiddleGain B h T (b u)=a)
    (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)
    (W:Set ↥c.val)(wu:W⊆Subtype.val ⁻¹' U)(iv:∀s y,F.eval s y∈W↔y∈W)
    (f:Ω×↥c.val→M)
    (inside:∀y:↥c.val,∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)∈H.outside)
    (read:∀y∈W,∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=partialMaterialMiddleFlight R c U b B h (n,y)):
    ∃k:ℝ→↥c.val→ℝ,(∀s y (hy:y∈W),k s y=theGenuineMarkedMiddleGain B h s (b ⟨y.val,wu hy⟩)) ∧ ∀y∈W,(∀s,0<k s y) ∧ k 0 y=1 ∧ k T y=a ∧
      (∀s t,k (s+t) y=k t y*k s (F.eval t y)) ∧ ∀s,sameStationaryNormalFibre H.flow.eval F.eval f s y (k s y):=by
  classical
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let J:=fun (m:X)(n:Ω)=>H.actualExpBase (m.val.point,n.1 • (B m).gaugedOutgoing (h m)+n.2 • (B m).gaugedIncoming (h m))
  let g:=theGenuineMarkedMiddleGain B h
  let k:=fun s (y:↥c.val)=>if hu:y.val∈U then g s (b ⟨y.val,hu⟩) else 1
  have atU(s:ℝ)(y:↥c.val)(hu:y.val∈U):k s y=g s (b ⟨y.val,hu⟩):=by simp only [k,dif_pos hu]
  obtain ⟨gp,e0,add,clock⟩:=on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain B h hp sys
  have reader(y:↥c.val)(hy:y∈W):∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=J (b ⟨y.val,wu hy⟩) n:=by
    filter_upwards [read y hy] with n ht
    intro sa sb
    simpa only [partialMaterialMiddleFlight,dif_pos (show y.val∈U from wu hy),J] using ht sa sb
  refine ⟨k,fun s y hy=>atU s y (wu hy),?_⟩
  intro y hy
  let m:=b ⟨y.val,wu hy⟩
  have mread(s:ℝ):b ⟨(F.eval s y).val,wu ((iv s y).mpr hy)⟩=H.originalDoubleKillingLabel s m:=
    act ⟨y.val,wu hy⟩ s _ (fr s y)
  refine ⟨fun s=>by rw [atU s y (wu hy)];exact gp s m,by rw [atU 0 y (wu hy)];exact e0 m,by rw [atU T y (wu hy)];exact price _ y.property,?_,?_⟩
  · intro s t
    rw [atU (s+t) y (wu hy),atU t y (wu hy),atU s (F.eval t y) (wu ((iv t y).mpr hy)),mread]
    exact add s t m
  · intro s
    rw [atU s y (wu hy)]
    have hnext:=reader (F.eval s y) ((iv s y).mpr hy)
    rw [mread] at hnext
    apply the_true_stationary_clock_on_one_physical_normal_fibre_is_unchanged_by_reading_it_in_two_other_native_positive_charts H.flow.eval F.eval f s y (g s m) (gp s m) (J m) (J (H.originalDoubleKillingLabel s m)) (reader y hy) hnext
    filter_upwards [reader y hy,inside y] with n re yes
    intro sa sb
    have q:J m n∈H.outside:=by rw [←re sa sb];exact yes sa sb
    exact clock s m n.1 n.2 q
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_observers_measured_gain_is_the_actual_stationary_multiplier_at_each_source_point_of_the_attained_middle_in_the_same_genuine_normal_tube
