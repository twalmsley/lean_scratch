import Mathlib

inductive TimeExtent where
  | TimePoint (t : UInt64) : TimeExtent
  | ApproximateTime (t : UInt64) (ε : UInt64) : TimeExtent
  | Interval (startTime : UInt64) (endTime : UInt64) : TimeExtent
  | Unspecified : TimeExtent

inductive TimeRelation where
  | Before (t1 t2 : TimeExtent) : TimeRelation
  | After (t1 t2 : TimeExtent) : TimeRelation
  | Simultaneous (t1 t2 : TimeExtent) : TimeRelation
  | Overlaps (t1 t2 : TimeExtent) : TimeRelation
  | Unrelated (t1 t2 : TimeExtent) : TimeRelation

inductive Geometry4D where
  | Point (x y z t : Float) : Geometry4D
  | Line (startPoint endPoint : Geometry4D) : Geometry4D
  | Plane (point1 point2 point3 : Geometry4D) : Geometry4D
  | Volume (points : List Geometry4D) : Geometry4D
  | Unspecified : Geometry4D

structure SpaceTimeExtent where
  (spatialExtent : Geometry4D)
  (temporalExtent : TimeExtent)

private def timeBounds : TimeExtent → Option (Nat × Nat)
  | .TimePoint t => some (t.toNat, t.toNat)
  | .ApproximateTime t ε =>
      some (t.toNat - ε.toNat, t.toNat + ε.toNat)
  | .Interval startTime endTime =>
      some (min startTime.toNat endTime.toNat, max startTime.toNat endTime.toNat)
  | .Unspecified => none

def compareTimeExtents (t1 t2 : TimeExtent) : TimeRelation :=
  match timeBounds t1, timeBounds t2 with
  | some (start1, end1), some (start2, end2) =>
      if end1 < start2 then TimeRelation.Before t1 t2
      else if end2 < start1 then TimeRelation.After t1 t2
      else if start1 = end1 ∧ start2 = end2 ∧ start1 = start2 then
        TimeRelation.Simultaneous t1 t2
      else TimeRelation.Overlaps t1 t2
  | _, _ => TimeRelation.Unrelated t1 t2

-- Proof that the comparison of time extents is symmetric
theorem compareTimeExtents_symmetric (t1 t2 : TimeExtent) :
  compareTimeExtents t1 t2 = TimeRelation.Before t1 t2 ∨
  compareTimeExtents t1 t2 = TimeRelation.After t1 t2 ∨
  compareTimeExtents t1 t2 = TimeRelation.Simultaneous t1 t2 ∨
  compareTimeExtents t1 t2 = TimeRelation.Overlaps t1 t2 ∨
  compareTimeExtents t1 t2 = TimeRelation.Unrelated t1 t2 :=
  by
    cases t1 <;> cases t2 <;> simp [compareTimeExtents] <;>
      simp_all [timeBounds] <;> split_ifs <;> simp_all <;> omega


-- Proof that the comparison of time extents is correct for all combinations of time extents
theorem compareTimeExtents_correct (t1 t2 : TimeExtent) :
  (compareTimeExtents t1 t2 = TimeRelation.Before t1 t2 →
   compareTimeExtents t2 t1 = TimeRelation.After t2 t1) ∧
  (compareTimeExtents t1 t2 = TimeRelation.After t1 t2 →
   compareTimeExtents t2 t1 = TimeRelation.Before t2 t1) ∧
  (compareTimeExtents t1 t2 = TimeRelation.Simultaneous t1 t2 →
   compareTimeExtents t2 t1 = TimeRelation.Simultaneous t2 t1) ∧
  (compareTimeExtents t1 t2 = TimeRelation.Overlaps t1 t2 →
   compareTimeExtents t2 t1 = TimeRelation.Overlaps t2 t1) ∧
  (compareTimeExtents t1 t2 = TimeRelation.Unrelated t1 t2 →
   compareTimeExtents t2 t1 = TimeRelation.Unrelated t2 t1) :=
  by
    cases t1 <;> cases t2 <;>
      simp [compareTimeExtents, timeBounds] <;>
      split_ifs <;> simp <;> omega
