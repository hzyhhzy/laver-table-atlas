# [The 27-state Laver table q(5) machine in Minecraft · 中文](README.md)

**[Download the creative world (Java 26.3)](downloads/laver-q5-27-java-26.3-world.zip) · [Download the Litematica schematic](downloads/laver-q5-27-java-26.3.litematic) · [Mechanism and build instructions](DESIGN.en.md)**

This vanilla redstone circuit implements the 27-state, two-symbol Turing machine described in this repository. Three decks of circuitry select what to write and which way to move. A piston train executes one transition per round trip. The position of a cobblestone block encodes each bit on a suspended tape. The dock generates stone for a new blank cell at each end. [Original program and proof](../q5-27/README.md)

![Overview of the machine with the three rule decks on the left, the shuttle equipment on the right, and the project title above.](images/overview.png)

## Start the machine

1. Unzip the world and put the `Stone Sweep Laver 27 - Compact` folder containing `level.dat` in your game instance's `saves` directory. Open it in **Minecraft Java Edition 26.3**. The world runs in vanilla.
2. Flip the lever beside spawn at `(230, 57, 246)`. Walk east along the glass pier, turn north, and right-click the boat from the light-blue glass. Stay aboard for long runs to keep the route loaded around you.
3. After the first round trip, the state changes from **1** to **11**. The lamps with weights 2 and 8 light up. Switching the lever off during a trip lets the shuttle finish that trip and park.

To place the machine in your own world, paste the schematic with Litematica in open space on the same game version. Keep the original orientation, include entities for the boat, and leave room for the tape to grow eastward. [Placement and first-step checks](DESIGN.en.md#using-the-schematic)

| Module map from above | State signs on the rule deck |
| --- | --- |
| [![Floor labels around the mechanism identify the controller, dock and tape equipment.](images/module-map.png)](images/module-map.png) | [![Signs along the walkway give separate transitions for reading zero and one.](images/rule-signs.png)](images/rule-signs.png) |
