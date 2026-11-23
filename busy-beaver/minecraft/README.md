# [Laver 表 q(5) 的 27 态红石图灵机 · English](README.en.md)

**[下载创造模式存档（Java 26.3）](downloads/laver-q5-27-java-26.3-world.zip) · [下载 Litematica 图纸](downloads/laver-q5-27-java-26.3.litematic) · [详细原理与生成方法](DESIGN.md)**

这台机器把 Atlas 的 27 态二符号程序装进了原版红石电路。三层程序板决定写什么、往哪走，一列活塞小车往返一趟，执行一步。悬空纸带用圆石的位置表示 0 或 1，车站的刷石机为纸带两端补上空白格。[原程序与数学证明](../q5-27/README.zh-CN.md)

![机器全景。左侧是三层程序板，右侧是车站、纸带和读写头，空中用方块拼出了项目标题。](images/overview.png)

## 开动机器

1. 解压存档，把里面含有 `level.dat` 的 `Stone Sweep Laver 27 - Compact` 文件夹放入所用游戏实例的 `saves`。用 **Minecraft Java 版 26.3** 打开，原版即可游玩。
2. 拨动出生点旁 `(230, 57, 246)` 的拉杆，沿玻璃栈桥向东走，再向北转，在浅蓝色玻璃处右键登船。长距离运行时随车乘坐，让沿途区块保持加载。
3. 第一趟回来后，状态从 **1** 变为 **11**。五盏状态灯中，权重 2 和 8 的两盏会亮。运行中关掉拉杆，小车会完成当前往返再停车。

图纸用于把机器放进自己的世界。用 Litematica 在同版本的空旷区域原向粘贴，启用实体以带上船，并在东侧为纸带留出延伸空间。[图纸放置与第一步核对方法](DESIGN.md#使用图纸)

| 模块俯视图 | 状态牌与程序板 |
| --- | --- |
| [![外围的方块标签标出控制电路、车站和纸带。](images/module-map.png)](images/module-map.png) | [![从检修道看状态牌，每个状态各有读 0、读 1 两条规则。](images/rule-signs.png)](images/rule-signs.png) |
