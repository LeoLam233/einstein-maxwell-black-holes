import C30RSeatEndsTheOriginalStationaryIsometryReadsBothPhysicalTensorsOnAnyActualLocallyTranslatedMaterialWriterAndEveryTrueJetOfAPeriodicCoefficientOnItsOpenAnnulusR3
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

local notation "Z" => actualNHSpacetimePhase Y

/-- A shrinking true period forces the limiting tensor itself to be
time-independent on this end. This is an equality of real coefficients,
not a replacement of the limit by a time average. -/
private theorem actualLimitUnderAPositiveScaledPeriod
 (g:ℝ→E→ℝ)(h:E→ℝ)(U:Set E)(tu:∀z∈U,∀s:ℝ,z+s • eAxis 0∈U)
 (T η:ℝ)(tp:0<T)(hp:0<η)
 (period:∀l∈Ioo (0:ℝ) η,∀z∈U,g l (z+(l*T) • eAxis 0)=g l z)
 (price:∀K:Set E,IsCompact K→K⊆U→∃a>0,∃C≥0,∀l∈Ioo (0:ℝ) a,∀z∈K,|g l z-h z|≤C*l)
 (z:E)(uz:z∈U)(ε:ℝ)(ep:0<ε):h (z+(ε*T) • eAxis 0)=h z:=by
 let w:=z+(ε*T) • eAxis 0
 have uw:w∈U:=tu z uz _
 let K:Set E:={z,w}
 have sub:K⊆U:=by intro p h;rcases (show p=z∨p=w by simpa [K] using h) with rfl|rfl;exact uz;exact uw
 obtain ⟨a,ap,C,cp,bd⟩:=price K ((isCompact_singleton (X:=E) (x:=w)).insert z) sub
 change h w=h z
 by_contra neq
 let gap:=|h w-h z|
 have pos:0<gap:=abs_pos.mpr (sub_ne_zero.mpr neq)
 let B:=2*(C+1)
 have pb:0<B:=by dsimp only [B];linarith
 let m:=min η (min a (gap/B))
 have mp:0<m:=lt_min hp (lt_min ap (div_pos pos pb))
 obtain ⟨n,hn⟩:=exists_nat_gt (ε/m)
 have np:0<(n:ℝ):=(div_pos ep mp).trans hn
 let l:=ε/(n:ℝ)
 have lp:0<l:=div_pos ep np
 have small:l<m:=(div_lt_iff₀ np).mpr (by have q:=(div_lt_iff₀ mp).mp hn;linarith only [q,mul_comm (n:ℝ) m])
 have la:l<a:=small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have leη:l<η:=small.trans_le (min_le_left _ _)
 let f:=fun t:ℝ=>g l (z+t • eAxis 0)
 have per:Periodic f (l*T):=by
   intro t;change g l (z+(t+l*T) • eAxis 0)=g l (z+t • eAxis 0)
   rw [add_smul,←add_assoc];exact period l ⟨lp,leη⟩ _ (tu z uz _)
 have N:(n:ℝ)*(l*T)=ε*T:=by dsimp only [l];field_simp [np.ne']
 have equal:g l w=g l z:=by
   have k:=per.nat_mul n 0
   change g l (z+(0+(n:ℝ)*(l*T)) • eAxis 0)=g l (z+0 • eAxis 0) at k
   simpa only [zero_add,N,zero_smul,add_zero,w] using k
 have wK:w∈K:=by simp [K]
 have zK:z∈K:=by simp [K]
 have bw:=bd l ⟨lp,la⟩ w wK
 have bz:=bd l ⟨lp,la⟩ z zK
 rw [equal] at bw
 have upper:gap≤2*(C*l):=by
   calc
    |h w-h z|≤|h w-g l z|+|g l z-h z|:=abs_sub_le _ _ _
    _≤2*(C*l):=by rw [abs_sub_comm (h w)];linarith only [bw,bz]
 have ls:l<gap/B:=small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
 have bad:= (lt_div_iff₀ pb).mp ls
 dsimp only [B] at bad
 nlinarith only [upper,bad,lp]

/-- Uniformity over the whole time axis on a compact physical spatial
window follows from compact four-dimensional prices and exact original
time translations of the same pulled-back fields. -/
theorem all_true_normalized_spacetime_jet_errors_on_the_whole_time_line_of_a_spatial_annulus_have_the_same_linear_rate_as_on_its_fundamental_time_slab
 (g:ℝ→Cov2)(h:Cov2)(U S:Set E)(uo:IsOpen U)(su:S⊆U)
 (tu:∀z∈U,∀s:ℝ,z+s • eAxis 0∈U)(ts:∀z∈S,∀s:ℝ,z+s • eAxis 0∈S)
 (T η:ℝ)(tp:0<T)(hp:0<η)(kc:IsCompact {z∈S|axisRead 0 z∈Icc (0:ℝ) T})
 (period:∀ε∈Ioo (0:ℝ) η,∀z∈U,g ε (z+(ε*T) • eAxis 0)=g ε z)
 (price:∀K:Set E,IsCompact K→K⊆U→∃a>0,∀i j:Ix4,∀I:List Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) a,∀z∈K,
   |gncActualOrdinaryWord I (fun w=>g ε w i j-h w i j) z|≤C*ε):
 ∃a>0,∀i j:Ix4,∀I:List Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) a,∀z∈S,|gncActualOrdinaryWord I (fun w=>g ε w i j-h w i j) z|≤C*ε:=by
 let K:={z∈S|axisRead 0 z∈Icc (0:ℝ) T}
 obtain ⟨a,ap,raw⟩:=price K kc fun z hz=>su hz.1
 refine ⟨min a (min η 1),lt_min ap (lt_min hp zero_lt_one),?_⟩
 intro i j I
 obtain ⟨C,cp,rate⟩:=raw i j I
 refine ⟨C,cp,?_⟩
 intro ε ep z zs
 have εa:ε<a:=ep.2.trans_le (min_le_left _ _)
 have εη:ε<η:=ep.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
 have ε1:ε<1:=ep.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
 let f:=fun w:E=>g ε w i j-h w i j
 have per(q:E)(qU:q∈U):f (q+(ε*T) • eAxis 0)=f q:=by
   have val:=actualLimitUnderAPositiveScaledPeriod (fun ε w=>g ε w i j) (fun w=>h w i j) U tu T η tp hp (fun l hl v hv=>congrFun (congrFun (period l hl v hv) i) j) (by
     intro L lc lu;obtain ⟨a,p,r⟩:=price L lc lu;exact ⟨a,p,r i j []⟩) q qU ε ep.1
   dsimp only [f];rw [period ε ⟨ep.1,εη⟩ q qU,val]
 have pd:=all_native_ordinary_words_of_a_scalar_preserve_a_genuine_time_translation_if_its_values_do_on_the_original_open_room U uo f ((ε*T) • eAxis 0) per I
 obtain ⟨q,qs,qt,_,eqv⟩:=gnc_actual_same_period_fundamental_representative S (gncActualOrdinaryWord I f) (ε*T) (mul_pos ep.1 tp) ts (fun v hv=>pd v (su hv)) z zs
 have cap:axisRead 0 q≤T:=qt.2.trans ((mul_le_mul_of_nonneg_right ε1.le tp.le).trans_eq (one_mul _))
 change |gncActualOrdinaryWord I f z|≤_
 rw [←eqv];exact rate ε ⟨ep.1,εa⟩ q ⟨qs,qt.1,cap⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_true_normalized_spacetime_jet_errors_on_the_whole_time_line_of_a_spatial_annulus_have_the_same_linear_rate_as_on_its_fundamental_time_slab
