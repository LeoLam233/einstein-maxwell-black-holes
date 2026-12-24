import C30RTod5TheBareOriginalExteriorAndAllItsActualPhysicalFillsUseOneLiteralCanonicalErnstGaugeAndOriginalADMHarmonicClock
import C30RSeatSpin.OriginalPhysicalTheOriginalQuotientAndItsActualLogarithmicChartsPayTheirOwnBoundaryHomology
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
universe uΩ vΩ
variable {M:Type uΩ}{S:Type vΩ}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
theorem the_same_finite_actual_cut_and_its_genuine_outer_and_inner_logarithmic_writers_fill_every_native_inner_cycle
 (H:ClassificationInput (M:=M) (S:=S))[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {I:Type*}[Finite I]{Z:I→Type uΩ}[∀i,TopologicalSpace (Z i)]
 (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
 (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))(a:ℝ)
 (inner:∀i,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Z i))(lo:I→ℝ)
 (ot:outer.target=Ioi a×ˢ(univ:Set ActualEndUnitSphere))(os:(C.room none:Set _) =outer.source)
 (od:C.depth none=(fun q=>(outer q).1))(it:∀i,(inner i).target=Ioi (lo i)×ˢ(univ:Set (Z i)))
 (couple:∀i:I,(C.room (some i):Set _)=(inner i).source ∧ C.depth (some i)=(fun q=>(inner i q).1)):
 ∀ (i:I)(base:Z i)(z:NativeChain (Z i) 1),nativeDel1 (Z i) z=0→∃w:NativeChain (Z i) 2,nativeDel2 (Z i) w=z:=by
 classical
 let Q:=OrbitSpace H.flow H.outside
 let Z':=actualCountedNativeAngles Z
 let lift : (ℝ×ActualEndUnitSphere)≃ₜ(ℝ×Z' none):=(Homeomorph.refl ℝ).prodCongr Homeomorph.ulift.symm
 let L:=outer.trans lift.toOpenPartialHomeomorph
 have ls:L.source=outer.source:=by
  ext q;change q∈outer.source ∧ lift (outer q)∈(univ:Set (ℝ×Z' none)) ↔ q∈outer.source;simp
 have lt:L.target=Ioi a ×ˢ(univ:Set (Z' none)):=by
  ext q;change q∈(univ:Set (ℝ×Z' none)) ∧ lift.symm q∈outer.target ↔ q∈Ioi a ×ˢ(univ:Set (Z' none))
  rw [ot];simp only [mem_univ,true_and,mem_prod,and_true];rfl
 let E₀:∀i:Option I,OpenPartialHomeomorph Q (ℝ×Z' i)
   | none=>L
   | some i=>inner i
 let f:=fun j:Option I=>j.elim a lo
 let g:=fun j:Option I=>max (C.start j) (f j)
 let hi:=fun j:Option I=>g j+1
 have tar(j:Option I):(E₀ j).target=Ioi (f j)×ˢ(univ:Set (Z' j)):=by cases j with | none=>exact lt | some i=>exact it i
 have src(j:Option I):(C.room j:Set Q)=(E₀ j).source:=by cases j with | none=>exact os.trans ls.symm | some i=>exact (couple i).1
 have dep(j:Option I)(x:Q):C.depth j x=(E₀ j x).1:=by cases j with | none=>exact congrFun od x | some i=>exact congrFun (couple i).2 x
 have closed(j:Option I)(b:ℝ)(bh:g j<b):IsClosed {x:Q|x∈(E₀ j).source ∧ b≤(E₀ j x).1}:=by
   convert C.closedHigh j b ((le_max_left _ _).trans bh.le) using 1
   ext x;change (x∈(E₀ j).source ∧ b≤(E₀ j x).1)↔(x∈(C.room j:Set Q) ∧ b≤C.depth j x)
   rw [src,dep]
 have sep:Pairwise (fun i k=>Disjoint (E₀ i).source (E₀ k).source):=by intro i k ik;rw [←src i,←src k];exact C.separate i k ik
 have eq(j:Option I):originalNativeLogStrictDepth (E₀ j) (hi j)=(C.above j (hi j):Set Q):=by
   ext x;change (x∈(E₀ j).source ∧ hi j<(E₀ j x).1)↔(x∈(C.room j:Set Q) ∧ hi j<C.depth j x);rw [src,dep]
 have compact:IsCompact (⋃j,originalNativeLogStrictDepth (E₀ j) (hi j))ᶜ:=by
   simp only [eq];exact c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C hi (fun i=>(le_max_left _ _).trans (lt_add_one _).le)
 obtain ⟨_,_,_,_,fill,_⟩:=the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles (I:=Option I) («Y»:=Z') H E₀ f g hi tar (fun _=>le_max_right _ _) (fun _=>lt_add_one _) closed sep compact
 intro i base z zc
 exact fill (some i) base z zc
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_finite_actual_cut_and_its_genuine_outer_and_inner_logarithmic_writers_fill_every_native_inner_cycle
